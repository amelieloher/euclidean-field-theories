module

public import SigmaModel.Statements.Replace.Filling
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-! `CompactReplaceArc` (P2:L1387), including equal and antipodal ends.
-/

public section

open SigmaModel.Compact SigmaModel.Replace

namespace SigmaModel

open Real in
private theorem arc_frame (a b : Sph 3) : ∃ w : Amb 3, ‖w‖ = 1 ∧ inner ℝ (a : Amb 3) w = 0 ∧
    (b : Amb 3) = cos (arccos (inner ℝ (a : Amb 3) b)) • (a : Amb 3) +
      sin (arccos (inner ℝ (a : Amb 3) b)) • w := by
  have ha : ‖(a : Amb 3)‖ = 1 := by simp
  have hb : ‖(b : Amb 3)‖ = 1 := by simp
  set c := inner ℝ (a : Amb 3) (b : Amb 3) with hc
  have hc1 : |c| ≤ 1 := by
    have := abs_real_inner_le_norm (a : Amb 3) (b : Amb 3); rwa [ha, hb, one_mul] at this
  obtain ⟨hcl, hcu⟩ := abs_le.1 hc1
  have hcos : cos (arccos c) = c := cos_arccos hcl hcu
  have hnorm : ‖(b : Amb 3) - c • (a : Amb 3)‖ ^ 2 = sin (arccos c) ^ 2 := by
    rw [norm_sub_sq_real, inner_smul_right, real_inner_comm, ← hc, norm_smul, ha, hb, mul_pow,
      Real.norm_eq_abs, sq_abs, sin_sq, hcos]; ring
  have hsn : 0 ≤ sin (arccos c) :=
    sin_nonneg_of_nonneg_of_le_pi (arccos_nonneg _) (arccos_le_pi _)
  have hn : ‖(b : Amb 3) - c • (a : Amb 3)‖ = sin (arccos c) :=
    (pow_left_inj₀ (norm_nonneg _) hsn two_ne_zero).1 hnorm
  by_cases hs : sin (arccos c) = 0
  · -- equal or antipodal ends: any orthogonal direction
    have hdim : 0 < Module.finrank ℝ (ℝ ∙ (a : Amb 3))ᗮ := by
      have h1 := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ (a : Amb 3))
      have h2 : Module.finrank ℝ (Amb 3) = 3 := by simp
      have h3 := finrank_span_singleton (K := ℝ) (v := (a : Amb 3)) (by
        intro h; rw [h] at ha; simp at ha)
      omega
    have : Nontrivial (ℝ ∙ (a : Amb 3))ᗮ := Module.finrank_pos_iff.1 hdim
    obtain ⟨w, hw⟩ := exists_ne (0 : (ℝ ∙ (a : Amb 3))ᗮ)
    have hw0 : ‖(w : Amb 3)‖ ≠ 0 := by simpa using hw
    have hwa : inner ℝ (a : Amb 3) (w : Amb 3) = 0 :=
      Submodule.mem_orthogonal_singleton_iff_inner_right.1 w.2
    refine ⟨‖(w : Amb 3)‖⁻¹ • (w : Amb 3), ?_, ?_, ?_⟩
    · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hw0]
    · rw [inner_smul_right, hwa, mul_zero]
    · rw [hs, zero_smul, add_zero, hcos]
      rw [hs, norm_eq_zero, sub_eq_zero] at hn; exact hn
  · refine ⟨(sin (arccos c))⁻¹ • ((b : Amb 3) - c • (a : Amb 3)), ?_, ?_, ?_⟩
    · rw [norm_smul, norm_inv, Real.norm_of_nonneg hsn, hn, inv_mul_cancel₀ hs]
    · rw [inner_smul_right, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, ha,
        ← hc]; ring
    · rw [smul_smul, mul_inv_cancel₀ hs, one_smul, hcos]; abel

open Real in
theorem CompactReplaceArc.proof : CompactReplaceArc.Stmt := by
  intro s hs a b
  have ha : ‖(a : Amb 3)‖ = 1 := by simp
  have hb : ‖(b : Amb 3)‖ = 1 := by simp
  obtain ⟨w, hw, haw, hbw⟩ := arc_frame a b
  set θ := arccos (inner ℝ (a : Amb 3) b) with hθ
  have hθ0 : 0 ≤ θ := arccos_nonneg _
  have hθπ : θ ≤ π := arccos_le_pi _
  let g : ℝ → Amb 3 := fun t => cos t • (a : Amb 3) + sin t • w
  have hgg : ∀ t t', inner ℝ (g t) (g t') = cos (t - t') := by
    intro t t'
    simp only [g, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      real_inner_self_eq_norm_sq, ha, hw, haw, real_inner_comm (a : Amb 3) w, cos_sub]
    simp; ring
  have hgn : ∀ t, ‖g t‖ = 1 := fun t => by
    have h := hgg t t
    rw [real_inner_self_eq_norm_sq, sub_self, cos_zero] at h
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h
  have hgd : ∀ t t', ‖g t - g t'‖ ≤ |t - t'| := fun t t' => by
    apply abs_le_of_sq_le_sq' _ (abs_nonneg _) |>.2
    rw [norm_sub_sq_real, hgg, hgn, hgn, sq_abs]
    have := one_sub_sq_div_two_le_cos (x := t - t'); linarith
  have hlow : θ ≤ π / 2 * ‖(a : Amb 3) - b‖ := by
    have h1 : 2 / π * (θ / 2) ≤ sin (θ / 2) := mul_le_sin (by linarith) (by linarith)
    have h2 : ‖(a : Amb 3) - b‖ ^ 2 = (2 * sin (θ / 2)) ^ 2 := by
      have hc : cos θ = inner ℝ (a : Amb 3) b := by
        have h := abs_real_inner_le_norm (a : Amb 3) (b : Amb 3)
        rw [ha, hb, one_mul] at h
        exact cos_arccos (abs_le.1 h).1 (abs_le.1 h).2
      have h3 : cos θ = 1 - 2 * sin (θ / 2) ^ 2 := by
        have h := cos_sq' (θ / 2)
        have h' := cos_two_mul (θ / 2)
        rw [show 2 * (θ / 2) = θ by ring] at h'
        linarith
      rw [norm_sub_sq_real, ha, hb, ← hc, h3]; ring
    have hsn : 0 ≤ sin (θ / 2) := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
    have h5 : ‖(a : Amb 3) - b‖ = 2 * sin (θ / 2) :=
      (pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h2
    rw [h5]
    have hπ := pi_pos
    calc θ = π * (2 / π * (θ / 2)) := by field_simp
      _ ≤ π * sin (θ / 2) := by gcongr
      _ = π / 2 * (2 * sin (θ / 2)) := by ring
  have hlen : (0 : ℝ) < s.len := by exact_mod_cast hs
  let c : Site 0 0 → ℤ := fun y => if s.dir = 0 then (y.1 - s.start.1 : ZMod 0) else
    (y.2 - s.start.2 : ZMod 0)
  have hcs : ∀ t : ℕ, c (s.start + t • step 0 0 s.dir) = t := by
    intro t
    rcases s with ⟨st, d, l⟩
    fin_cases d <;> simp [c, step] <;> rfl
  refine ⟨fun y => ⟨g (θ * (c y / s.len)), by simp [hgn]⟩, ?_, ?_, ?_⟩
  · ext1
    have h := hcs 0
    simp only [zero_smul, add_zero, Nat.cast_zero] at h
    simp [h, g]
  · ext1
    have h : c s.tip = s.len := hcs s.len
    simp only [h, Int.cast_natCast, div_self hlen.ne', mul_one]
    exact hbw.symm
  · intro e he
    simp only [MeshSegment.bonds, Finset.mem_image, Finset.mem_range] at he
    obtain ⟨t, ht, rfl⟩ := he
    have h1 : Bond.tip ((s.start + t • step 0 0 s.dir, s.dir) : Bond 0) =
        s.start + (t+1) • step 0 0 s.dir := by
      simp [Bond.tip, add_smul, add_assoc]
    have h0 := hcs t
    have h2 := hcs (t+1)
    simp only [chord, h1, h0, h2]
    refine (hgd _ _).trans ?_
    have h3 : θ * (((t:ℕ):ℤ) / (s.len:ℝ)) -
        θ * ((((t+1:ℕ)):ℤ) / (s.len:ℝ)) = -(θ / s.len) := by
      push_cast; field_simp; ring
    rw [h3, abs_neg, abs_of_nonneg (by positivity)]
    gcongr
    exact le_min hθπ hlow

end SigmaModel
