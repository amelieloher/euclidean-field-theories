module

public import SigmaModel.Proofs.Del.SliceBalls.Fibre

/-! Uniform covers of the endpoint fibre in `DelSliceBalls`, P2:L3929–3932. -/

public section

namespace SigmaModel.DelSliceBalls

open Compact Del MeasureTheory Metric Set
open scoped ENNReal

/-- A finite cover in a single sphere gives a uniformly sized cover on each fibre. -/
theorem fibre_cover (N : ℕ) {r : ℝ} (hr : 0 < r) :
    ∃ K : ℕ, 0 < K ∧ ∀ (R : ℕ) [NeZero R] (P : Finset (Site R R)), P.card ≤ N →
      ∀ e : Spins R 3, ∃ S : Finset (Spins R 3), S.card ≤ K ∧
        ∀ q : Spins R 3, agreesOff P e q → ∃ v ∈ S, q ∈ ball v r := by
  classical
  obtain ⟨S, hS⟩ := (isCompact_univ : IsCompact (univ : Set (Sph 3))).elim_finite_subcover
    (fun v => ball v r) (fun _ => isOpen_ball) (fun q _ =>
      mem_iUnion.mpr ⟨q, mem_ball_self hr⟩)
  let K := max 1 S.card ^ N
  refine ⟨K, pow_pos (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) _, ?_⟩
  intro R _ P hP e
  let T := (Finset.univ : Finset (P → S)).image
    (fun q => attach P e (fun x => (q x : Sph 3)))
  refine ⟨T, Finset.card_image_le.trans ?_, ?_⟩
  · rw [Finset.card_univ, Fintype.card_fun, Fintype.card_coe, Fintype.card_coe]
    exact (Nat.pow_le_pow_left (le_max_right _ _) _).trans
      (Nat.pow_le_pow_right (by simp) hP)
  · intro q hq
    have h (x : P) : ∃ v : S, q x ∈ ball (v : Sph 3) r := by
      obtain ⟨v, hv⟩ := mem_iUnion.mp (hS (mem_univ (q x)))
      obtain ⟨hvS, hqv⟩ := mem_iUnion.mp hv
      exact ⟨⟨v, hvS⟩, hqv⟩
    choose d hd using h
    refine ⟨attach P e (fun x => (d x : Sph 3)), Finset.mem_image.mpr ⟨d, by simp, rfl⟩, ?_⟩
    change dist q (attach P e _) < r
    conv_lhs => rw [← attach_of_agreesOff hq]
    rw [(attach_isometry P e).dist_eq]
    exact (dist_pi_lt_iff hr).2 hd

/-- A lower integral over a finite cover is bounded by the sum on the members. -/
theorem lintegral_le_cover_sum {X I : Type*} [MeasurableSpace X] (μ : Measure X)
    (T : Finset I) (S : I → Set X) (hS : ∀ i, MeasurableSet (S i))
    (hcover : ∀ᵐ x ∂μ, ∃ i ∈ T, x ∈ S i) {f : X → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ x, f x ∂μ) ≤ ∑ i ∈ T, ∫⁻ x in S i, f x ∂μ := by
  classical
  simp_rw [← lintegral_indicator (hS _)]
  rw [← lintegral_finsetSum _ (fun i _ => hf.indicator (hS i))]
  apply lintegral_mono_ae
  filter_upwards [hcover] with x hx
  obtain ⟨i, hi, hxi⟩ := hx
  exact (le_of_eq (indicator_of_mem hxi _).symm).trans
    (Finset.single_le_sum (f := fun j => (S j).indicator f x) (fun _ _ => bot_le) hi)

end SigmaModel.DelSliceBalls
