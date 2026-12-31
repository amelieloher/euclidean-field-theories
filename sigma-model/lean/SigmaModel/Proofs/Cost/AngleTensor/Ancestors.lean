module

public import SigmaModel.Proofs.Lift.BandFine.Geometry
public import SigmaModel.Statements.Spin.Errors

/-!
# Ancestor counts for the spatial average of prediction errors
The fibre estimate used at L5020–L5024, for a compatible rectangular history.
-/

public section

open scoped BigOperators

namespace SigmaModel.CostAngleTensor

noncomputable section

open Classical

variable {φ : ℝ → ℝ} {L J : ℕ} {X : TorusChain}

/-- Each wrapped ancestor fibre has the cardinality of an ordinary cell. -/
theorem ancestor_fibre_card (hL : 0 < L)
    (hX : X.IsCompatible (fun _ => ordinaryGrid φ L) J)
    (l m : ℕ) (hm : l + m ≤ J) (y : X.Grp (l + m)) :
    ((Finset.univ.filter (fun x => X.liftAncestor (fun _ => ordinaryGrid φ L) l m x = y)).card :
      ℝ) = (L : ℝ) ^ (2 * m) := by
  have h := LiftBandFine.sum_ancestor hL hX l m hm
    (fun z => if z = y then (1 : ℝ) else 0)
  simpa [Finset.sum_filter] using h

/-- Coefficients on a finite torus are placed on their canonical lifts. -/
def liftCoefficients (X : TorusChain) (l : ℕ) (S : Finset (X.Grp l))
    (a : X.Grp l → ℝ) : Lattice →₀ ℝ :=
  Finsupp.onFinset (S.image (X.per l).lift)
    (fun z => if z ∈ S.image (X.per l).lift then a ((X.per l).proj z) else 0)
    (by intro z hz; by_contra! h; exact hz (by simp [h]))

theorem liftCoefficients_sum {E : Type} [AddCommMonoid E]
    (l : ℕ) (S : Finset (X.Grp l)) (a : X.Grp l → ℝ)
    (f : Lattice → ℝ → E) (hf : ∀ x, f x 0 = 0) :
    (liftCoefficients X l S a).sum f = ∑ x ∈ S, f ((X.per l).lift x) (a x) := by
  classical
  unfold liftCoefficients
  have hinj : Function.Injective (X.per l).lift :=
    Function.LeftInverse.injective (X.per l).proj_lift
  rw [Finsupp.sum_of_support_subset _ Finsupp.support_onFinset_subset _ (fun x _ => hf x),
    Finset.sum_image (fun _ _ _ _ h => hinj h)]
  apply Finset.sum_congr rfl
  intro x hx
  have hm : (X.per l).lift x ∈ S.image (X.per l).lift := Finset.mem_image_of_mem _ hx
  simp only [Finsupp.onFinset_apply, hm, ite_true, (X.per l).proj_lift]

theorem lifted_mass_bound (hL : 0 < L)
    (hX : X.IsCompatible (fun _ => ordinaryGrid φ L) J)
    (l h m : ℕ) (hh : l + h ≤ J) (hm : m ≤ h) (S : Finset (X.Grp l))
    (a : X.Grp l → ℝ) (A : ℝ) (hA : 0 ≤ A) (ha : ∀ x ∈ S, |a x| ≤ A)
    (y : X.Grp (l + m)) :
    spinAncestorMass (X.per (l + m)) (fun _ => ordinaryGrid φ L) l m
        (liftCoefficients X l S a) y ≤ A * (L : ℝ) ^ (2 * m) := by
  classical
  unfold spinAncestorMass
  rw [liftCoefficients_sum _ _ _ _ (by simp)]
  change (∑ x ∈ S, if X.liftAncestor (fun _ => ordinaryGrid φ L) l m x = y
    then |a x| else 0) ≤ _
  rw [← Finset.sum_filter]
  calc
    _ ≤ ∑ x ∈ S.filter (fun x =>
          X.liftAncestor (fun _ => ordinaryGrid φ L) l m x = y), A :=
      Finset.sum_le_sum fun x hx => ha x (Finset.mem_filter.mp hx).1
    _ ≤ _ := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_comm _ A,
        ← ancestor_fibre_card hL hX l m (by omega) y]
      apply mul_le_mul_of_nonneg_left _ hA
      have hs : S.filter (fun x => X.liftAncestor (fun _ => ordinaryGrid φ L) l m x = y) ⊆
          Finset.univ.filter (fun x => X.liftAncestor (fun _ => ordinaryGrid φ L) l m x = y) :=
        Finset.filter_subset_filter _ (Finset.subset_univ S)
      exact_mod_cast Finset.card_le_card hs

/-- The square sum of grouped absolute masses has the relative side-length
factor of L5020. -/
theorem ancestor_mass_l2 (hL : 0 < L)
    (hX : X.IsCompatible (fun _ => ordinaryGrid φ L) J)
    (l h m : ℕ) (hh : l + h ≤ J) (hm : m ≤ h)
    (y : X.Grp (l + h)) (z : X.Grp l → ℝ) (A : ℝ) (hA : 0 ≤ A)
    (hz : ∀ x, |z x| ≤ A) :
    let S := Finset.univ.filter (fun x =>
      X.liftAncestor (fun _ => ordinaryGrid φ L) l h x = y)
    let a := fun x => (S.card : ℝ)⁻¹ * z x
    let c := liftCoefficients X l S a
    let Γ := spinAncestorMass (X.per (l + m)) (fun _ => ordinaryGrid φ L) l m c
    c.sum (fun _ v => |v|) ≤ A ∧
      Real.sqrt (∑ Y, Γ Y ^ 2) ≤ A * ((L : ℝ) ^ m / (L : ℝ) ^ h) := by
  intro S a c Γ
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  have hS : (S.card : ℝ) = (L : ℝ) ^ (2 * h) := ancestor_fibre_card hL hX l h hh y
  have hSpos : 0 < (S.card : ℝ) := by rw [hS]; positivity
  have ha (x : X.Grp l) : |a x| ≤ (S.card : ℝ)⁻¹ * A := by
    dsimp [a]
    rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hSpos.le)]
    exact mul_le_mul_of_nonneg_left (hz x) (inv_nonneg.mpr hSpos.le)
  have htotal : c.sum (fun _ v => |v|) ≤ A := by
    dsimp only [c]
    rw [liftCoefficients_sum _ _ _ _ (by simp)]
    calc
      _ ≤ ∑ x ∈ S, (S.card : ℝ)⁻¹ * A := Finset.sum_le_sum fun x _ => ha x
      _ = A := by rw [Finset.sum_const, nsmul_eq_mul]; field_simp
  refine ⟨htotal, ?_⟩
  have hΓ (Y : X.Grp (l + m)) : Γ Y =
      ∑ x ∈ S, if X.liftAncestor (fun _ => ordinaryGrid φ L) l m x = Y then |a x| else 0 := by
    dsimp only [Γ, spinAncestorMass, c]
    rw [liftCoefficients_sum _ _ _ _ (by simp)]
    rfl
  have hΓpos Y : 0 ≤ Γ Y := by
    rw [hΓ]; exact Finset.sum_nonneg fun x _ => by split <;> positivity
  have hSum : ∑ Y, Γ Y = c.sum (fun _ v => |v|) := by
    simp_rw [hΓ]
    rw [Finset.sum_comm]
    simp [eq_comm, c, liftCoefficients_sum]
  have hmax Y : Γ Y ≤ (S.card : ℝ)⁻¹ * A * (L : ℝ) ^ (2 * m) :=
    lifted_mass_bound hL hX l h m hh hm S a _ (by positivity) (fun x _ => ha x) Y
  have hsq : ∑ Y, Γ Y ^ 2 ≤ (S.card : ℝ)⁻¹ * A * (L : ℝ) ^ (2 * m) * A := by
    calc
      _ ≤ ∑ Y, ((S.card : ℝ)⁻¹ * A * (L : ℝ) ^ (2 * m)) * Γ Y :=
        Finset.sum_le_sum fun Y _ => by
          rw [pow_two]
          exact mul_le_mul_of_nonneg_right (hmax Y) (hΓpos Y)
      _ ≤ _ := by rw [← Finset.mul_sum, hSum]; gcongr
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  rw [hS] at hsq
  rw [mul_pow, div_pow]
  exact hsq.trans_eq (by rw [mul_comm 2 m, mul_comm 2 h, pow_mul, pow_mul]; ring)

end

end SigmaModel.CostAngleTensor

