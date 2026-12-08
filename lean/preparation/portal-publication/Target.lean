import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.RingTheory.Ideal.Quotient.Basic

/-!
Adapted from the TrureTuring Mathlib formalization by the Omega Institute.
Upstream commit 6c7958c1a9364a81a5d84f1ec67bd3484a2915ea, Apache-2.0.
The target keeps its definitions of the free module and the induced quotient product.
-/

open Module

private abbrev V (S : Type*) := Fin 2 → S

private abbrev Product (S : Type*) [CommRing S] :=
  V S →ₗ[S] V S →ₗ[S] V S

/-- A perfect evolution product on the free rank-two module, with its natural basis. -/
structure KMVPerfectEvolution (S : Type*) [CommRing S] where
  mul : (Fin 2 → S) →ₗ[S] (Fin 2 → S) →ₗ[S] (Fin 2 → S)
  basis : Basis (Fin 2) S (Fin 2 → S)
  natural : ∀ i j, i ≠ j → mul (basis i) (basis j) = 0
  perfect : Submodule.span S (Set.range fun xy : (Fin 2 → S) × (Fin 2 → S) => mul xy.1 xy.2) = ⊤

/-- Isomorphism of the bilinear products by a linear equivalence of their common carrier. -/
def kmvMultiplicativelyEquivalent (S : Type*) [CommRing S]
    {M : Type*} [AddCommGroup M] [Module S M] (μ ν : M →ₗ[S] M →ₗ[S] M) : Prop :=
  ∃ F : M ≃ₗ[S] M, ∀ x y, F (μ x y) = ν (F x) (F y)

private noncomputable abbrev standardBasis (S : Type*) [CommRing S] : Basis (Fin 2) S (V S) :=
  Pi.basisFun S (Fin 2)

private noncomputable def fromTable {S : Type*} [CommRing S]
    (table : Fin 2 → Fin 2 → V S) : Product S :=
  (standardBasis S).constr S fun i => (standardBasis S).constr S (table i)

private abbrev coordinateIdeal {S : Type*} [CommRing S] (I : Ideal S) : Ideal (V S) :=
  Ideal.pi fun _ : Fin 2 => I

/-- The coordinatewise ideal submodule of the free module is exactly IV. -/
private theorem smul_top_eq_coordinateIdeal {S : Type*} [CommRing S] (I : Ideal S) :
    I • (⊤ : Submodule S (V S)) = (coordinateIdeal I).restrictScalars S := by
  apply le_antisymm
  · refine Submodule.smul_le.mpr fun r hr x _ => (Ideal.mem_pi _ _).mpr fun i => ?_
    exact I.mul_mem_right (x i) hr
  · intro x hx
    have hx' : ∀ i, x i ∈ I := (Ideal.mem_pi _ x).mp hx
    rw [← (standardBasis S).sum_repr x]
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem_smul (by simpa using hx' i) Submodule.mem_top

/-- The actual module quotient V/IV. -/
abbrev KMVQuotientModule {S : Type*} [CommRing S] (I : Ideal S) :=
  (Fin 2 → S) ⧸ (I • (⊤ : Submodule S (Fin 2 → S)))

private def reduce {S : Type*} [CommRing S] (I : Ideal S) (x : V S) : V (S ⧸ I) :=
  fun i => Ideal.Quotient.mk I (x i)

/-- Coefficient reduction identifies V/IV with (S/I)². -/
private noncomputable def quotientModel {S : Type*} [CommRing S] (I : Ideal S) :
    KMVQuotientModule I ≃ₗ[S ⧸ I] V (S ⧸ I) where
  toAddEquiv :=
    (Submodule.quotEquivOfEq _ _ (smul_top_eq_coordinateIdeal I)).toAddEquiv.trans
      (Ideal.piQuotEquiv (Fin 2) I).toAddEquiv
  map_smul' := by
    rintro ⟨a⟩ ⟨x⟩
    change reduce I (a • x) = Ideal.Quotient.mk I a • reduce I x
    funext i
    exact map_mul (Ideal.Quotient.mk I) a (x i)

/-- Extend the reduced multiplication table bilinearly over S/I. -/
private noncomputable def residueProduct {S : Type*} [CommRing S] (I : Ideal S)
    (μ : Product S) : Product (S ⧸ I) :=
  fromTable fun i j => reduce I (μ (standardBasis S i) (standardBasis S j))

/-- Multiplication on the actual quotient module, expressed via the linear equivalence
to the coordinate model. -/
noncomputable def kmvQuotientProduct {S : Type*} [CommRing S] (I : Ideal S)
    (μ : (Fin 2 → S) →ₗ[S] (Fin 2 → S) →ₗ[S] (Fin 2 → S)) :
    KMVQuotientModule I →ₗ[S ⧸ I] KMVQuotientModule I →ₗ[S ⧸ I] KMVQuotientModule I :=
  let q := quotientModel I
  (q.symm.arrowCongr q.symm).toLinearMap.comp ((residueProduct I μ).comp q.toLinearMap)

/-- The perfect free rank-two restriction of the reconstruction clause in Question 4. -/
def wishpool_target_prop : Prop :=
  ∀ (S : Type) [CommRing S], ∀ A B : KMVPerfectEvolution S,
    (∀ I : Ideal S, I.IsMaximal →
      kmvMultiplicativelyEquivalent (S ⧸ I) (kmvQuotientProduct I A.mul) (kmvQuotientProduct I B.mul)) →
    kmvMultiplicativelyEquivalent S A.mul B.mul
