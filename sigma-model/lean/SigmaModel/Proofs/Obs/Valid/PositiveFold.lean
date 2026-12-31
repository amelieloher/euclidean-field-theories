module

public import SigmaModel.Proofs.Obs.Valid.BoxPositivity
public import SigmaModel.Proofs.Obs.TorusStep.Periodisation

/-! Positivity is preserved by periodisation over a rank-two integer period group, L1011. -/

public section

namespace SigmaModel.ObsValid

open ObsTorus ObsTorus.PeriodQuotient

variable {X U : Type} (P : PeriodQuotient (ℤ × ℤ) X U)

private theorem shift_injective (u : U) : Function.Injective (fun a => P.shift a (P.lift u)) := by
  intro a b h
  have he := congrArg (P.shift (-b)) h
  rw [← P.add_shift, ← P.add_shift, neg_add_cancel, P.zero_shift] at he
  exact (neg_add_eq_zero.mp (P.free _ _ he)).symm

private theorem lift_injective : Function.Injective
    (fun p : (ℤ × ℤ) × U => P.shift p.1 (P.lift p.2)) := by
  rintro ⟨a,u⟩ ⟨b,v⟩ h
  have huv : u = v := by
    have hp := congrArg P.proj h
    rw [P.proj_shift, P.proj_shift, P.proj_lift u, P.proj_lift v] at hp
    exact hp
  subst v
  exact Prod.ext (shift_injective P u h) rfl

private noncomputable def fibreEquiv (u : U) : (ℤ × ℤ) ≃ {x : X // P.proj x = u} :=
  Equiv.ofBijective (fun a => ⟨P.shift a (P.lift u),
    (P.proj_shift _ _).trans (P.proj_lift _)⟩) ⟨fun a b h =>
      shift_injective P u (congrArg Subtype.val h), by
      intro x
      obtain ⟨a, ha⟩ := (P.orbit (P.lift u) x.val).mp
        ((P.proj_lift _).trans x.property.symm)
      exact ⟨a, Subtype.ext ha⟩⟩

private theorem shift_entry {A : X → X → ℝ} (hi : P.Invariant P A)
    (a b : ℤ × ℤ) (u v : U) :
    A (P.shift a (P.lift u)) (P.shift b (P.lift v)) =
      A (P.lift u) (P.shift (b - a) (P.lift v)) := by
  rw [← hi (-a) (P.shift a (P.lift u)) (P.shift b (P.lift v)), ← P.add_shift,
    ← P.add_shift, neg_add_cancel, P.zero_shift, sub_eq_add_neg, add_comm b]

/-- A symmetric positive kernel with summable absolute rows has a positive folded quadratic form. -/
theorem fold_quad_nonneg [Fintype U] (A : X → X → ℝ) (hi : P.Invariant P A)
    (ha : ∀ x, Summable fun y => ‖A x y‖)
    (hp : ∀ (S : Finset X) (g : X → ℝ), 0 ≤ ∑ x ∈ S, ∑ y ∈ S, g x * A x y * g y)
    (f : U → ℝ) : 0 ≤ ∑ u, ∑ v, f u * P.fold P A u v * f v := by
  classical
  let k (a : ℤ × ℤ) := ∑ u, ∑ v, f u * A (P.lift u) (P.shift a (P.lift v)) * f v
  have hs (u v : U) : Summable (fun a => ‖f u * A (P.lift u) (P.shift a (P.lift v)) * f v‖) := by
    simp only [norm_mul]
    exact (((ha (P.lift u)).comp_injective (shift_injective P v)).mul_left _).mul_right _
  have hk : Summable (fun a => ‖k a‖) := by
    have hmajor : Summable (fun a => ∑ u, ∑ v,
        ‖f u * A (P.lift u) (P.shift a (P.lift v)) * f v‖) :=
      summable_sum fun u _ => summable_sum fun v _ => hs u v
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_ hmajor
    intro a
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun u _ => norm_sum_le _ _)
  have hbox (n : ℕ) : 0 ≤ ∑ a ∈ latticeBox n, ∑ b ∈ latticeBox n, k (b - a) := by
    let S := (latticeBox n ×ˢ (Finset.univ : Finset U)).image
      (fun p => P.shift p.1 (P.lift p.2))
    have h := hp S (f ∘ P.proj)
    dsimp only [S] at h
    rw [Finset.sum_image (fun _ _ _ _ h => lift_injective P h)] at h
    have hproj (u : U) : P.proj (P.lift u) = u := P.proj_lift u
    simp_rw [Finset.sum_image (fun _ _ _ _ h => lift_injective P h),
      Finset.sum_product, Function.comp_apply, P.proj_shift, hproj, shift_entry P hi] at h
    dsimp only [k]
    simpa only [Finset.sum_comm (s := (Finset.univ : Finset U)) (t := latticeBox n)] using h
  have h := nonneg_tsum_of_box k hk hbox
  have hsum (u v : U) :
      (∑' a, A (P.lift u) (P.shift a (P.lift v))) = P.fold P A u v := by
    unfold PeriodQuotient.fold foldKernel
    exact (fibreEquiv P v).tsum_eq (fun z => A (P.lift u) z.val)
  dsimp only [k] at h
  rw [Summable.tsum_finsetSum (fun u _ => summable_sum fun v _ => (hs u v).of_norm)] at h
  simp_rw [Summable.tsum_finsetSum (fun v _ => (hs _ v).of_norm),
    tsum_mul_right, tsum_mul_left, hsum] at h
  exact h

end SigmaModel.ObsValid
