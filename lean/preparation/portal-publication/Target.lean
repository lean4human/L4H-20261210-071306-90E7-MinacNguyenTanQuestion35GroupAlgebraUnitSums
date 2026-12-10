import Mathlib

open scoped BigOperators

/-- Every element is a sum of exactly n members of S, allowing repetition. -/
def MinacNguyenTanQuestion35.HasNSumProperty {R : Type*} [AddCommMonoid R]
    (S : Set R) (n : ℕ) : Prop :=
  ∀ r : R, ∃ a : Fin n → R, (∀ i, a i ∈ S) ∧ ∑ i, a i = r

/-- The group algebra augmentation sends each group basis vector to one. -/
noncomputable def MinacNguyenTanQuestion35.augmentation (F G : Type*) [Field F] [Group G] :
    MonoidAlgebra F G →ₐ[F] F :=
  MonoidAlgebra.lift F F G (1 : G →* F)

/-- The subgroup of units whose augmentations belong to U. -/
noncomputable def MinacNguyenTanQuestion35.augmentationUnitSubgroup
    (F G : Type*) [Field F] [Group G] (U : Subgroup Fˣ) :
    Subgroup (MonoidAlgebra F G)ˣ :=
  U.comap (Units.map (MinacNguyenTanQuestion35.augmentation F G).toRingHom.toMonoidHom)

/-- Mináč, Nguyen and Tân, Question 3.5. -/
def wishpool_target_prop : Prop :=
  ∀ (F G : Type*) [Field F] [Group G] [Finite F] [Finite G]
    (U : Subgroup Fˣ) (_ : (-1 : Fˣ) ∈ U)
    (n : ℕ) (_ : 2 < Nat.card F) (_ : 2 ≤ n),
    MinacNguyenTanQuestion35.HasNSumProperty (Units.val '' (U : Set Fˣ)) n →
      MinacNguyenTanQuestion35.HasNSumProperty
        (Units.val '' (MinacNguyenTanQuestion35.augmentationUnitSubgroup F G U :
          Set (MonoidAlgebra F G)ˣ)) n
