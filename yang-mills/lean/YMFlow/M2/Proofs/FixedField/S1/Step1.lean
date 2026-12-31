module

public import YMFlow.M2.Proofs.FixedField.S1.Formula
public import YMFlow.M2.Proofs.FixedField.S1.GaussF
public import YMFlow.M2.Proofs.FixedField.S1.Gfun
public import YMFlow.M2.Proofs.FixedField.S1.LogDiag

/-!
# l.fixedfield, Step 1 on one torus: `-log I(e^{sB}) + log I(1) = s^{-2}(g(s) - g(0)) + h(s) - h(0) + o(s²)`

`g(σ) = Φ(U₀(σ), V_σ)`, `h(σ) = W_1(U₀(σ)) + ½ log det M(σ)` (`M` the symmetrised Hessian of `F0` at `(σ, 0)`),
for the Laplace integral of radius `r` and parameter `β = s^{-2}`.
-/

@[expose] public section

noncomputable section

open scoped Topology
open Filter Metric

namespace YMFlow.M2.Proofs.FixedField.S1

variable {N : ℕ} {ε c : ℝ} {Cj : ℕ → ℝ}

variable {K : Construction N ε} {q : ℕ} {W : Fin (q + 1) → LocalAction N c Cj} {Lc : ℕ+}
  {Ustar : Field (Torus Lc) (SU N) → Field (Torus (K.fineSide Lc)) (SU N)} {B : Field (Torus Lc) (Lie N)}
  {H : HaarChart N} {δ C r r' cH : ℝ}

/-- `h(σ) = W_1(U₀(σ)) + ½ log det M(σ)`. -/
def hfun (K : Construction N ε) {q : ℕ} (W : Fin (q + 1) → LocalAction N c Cj) {Lc : ℕ+}
    (Ustar : Field (Torus Lc) (SU N) → Field (Torus (K.fineSide Lc)) (SU N)) (B : Field (Torus Lc) (Lie N))
    (σ : ℝ) : ℝ :=
  ∑ h ∈ Finset.univ.filter (fun h : Fin (q + 1) => (h : ℕ) = 1), wfun K W Ustar B h σ +
    1 / 2 * Real.log (hmat (F0 K W Ustar B) σ).det

theorem contDiffAt_hfun (hN : 0 < N) (hR : Rad K W Lc H δ C) (hT : CritT K (W 0) Lc r r' cH Ustar)
    (hrδ : 3 * C * r ≤ δ) (hr : 0 < r) (hr' : 0 < r') (hdet : 0 < (hmat (F0 K W Ustar B) 0).det) :
    ContDiffAt ℝ 3 (hfun K W Ustar B) 0 := by
  have h5 := smooth_F0 (B := B) hN hR hT hrδ hr hr'
  have hd := contDiffAt_hmat_det (n := 3) (F := F0 K W Ustar B) (by exact_mod_cast h5)
  refine (ContDiffAt.sum fun h _ => ((contDiffAt_wfun hN hR hT hrδ hr' h).of_le (by norm_num))).add
    (contDiffAt_const.mul ?_)
  exact (by exact_mod_cast hd : ContDiffAt ℝ 3 (fun σ => (hmat (F0 K W Ustar B) σ).det) 0).log hdet.ne'

/-- The terms `h ≥ 2` are `o(s²)`. -/
theorem tail_small (hN : 0 < N) (hR : Rad K W Lc H δ C) (hT : CritT K (W 0) Lc r r' cH Ustar)
    (hrδ : 3 * C * r ≤ δ) (hr' : 0 < r') {η : ℝ} (hη : 0 < η) :
    ∃ δ₁ > 0, ∀ s, 0 < s → s < δ₁ →
      |s ^ 2 * ∑ h ∈ Finset.univ.filter (fun h : Fin (q + 1) => 2 ≤ (h : ℕ)),
        s ^ (2 * (h : ℕ) - 4) * (wfun K W Ustar B h s - wfun K W Ustar B h 0)| ≤ η * s ^ 2 := by
  have hq : (0 : ℝ) < q + 1 := by positivity
  have hev : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ h : Fin (q + 1), |wfun K W Ustar B h s - wfun K W Ustar B h 0| ≤ η / (q + 1) :=
    eventually_all.2 fun h => by
      have hc := (contDiffAt_wfun (B := B) hN hR hT hrδ hr' h).continuousAt
      have := hc.eventually (closedBall_mem_nhds (wfun K W Ustar B h 0) (div_pos hη hq))
      exact this.mono fun s hs => by rwa [Real.dist_eq] at hs
  obtain ⟨δ₁, hδ₁, hP⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨min δ₁ 1, lt_min hδ₁ one_pos, fun s hs hsd => ?_⟩
  have hP' := hP (by rw [Real.dist_eq, sub_zero, abs_of_pos hs]; exact hsd.trans_le (min_le_left _ _))
  have hs1 : s ≤ 1 := (hsd.trans_le (min_le_right _ _)).le
  have hb := abs_filter_sum_le (S := Finset.univ.filter (fun h : Fin (q + 1) => 2 ≤ (h : ℕ)))
    (f := fun h => s ^ (2 * (h : ℕ) - 4) * (wfun K W Ustar B h s - wfun K W Ustar B h 0))
    (div_pos hη hq).le fun h _ => by
      rw [abs_mul, abs_of_nonneg (by positivity)]
      calc s ^ (2 * (h : ℕ) - 4) * |wfun K W Ustar B h s - wfun K W Ustar B h 0|
          ≤ 1 * (η / (q + 1)) := mul_le_mul (pow_le_one₀ hs.le hs1) (hP' h) (abs_nonneg _) zero_le_one
        _ = η / (q + 1) := one_mul _
  rw [abs_mul, abs_of_nonneg (by positivity)]
  calc s ^ 2 * _ ≤ s ^ 2 * ((q + 1) * (η / (q + 1))) := mul_le_mul_of_nonneg_left hb (by positivity)
    _ = η * s ^ 2 := by field_simp

/-- `log Z₀(σ) = log Z - ½ log det M(σ)`. -/
theorem log_Zf_eq {ι : Type} [Fintype ι] [DecidableEq ι] (F0 F1 : ℝ × EuclideanSpace ℝ ι → ℝ) {σ c : ℝ}
    (hc : 0 < c) (h : ∀ z, c * ‖z‖ ^ 2 ≤ tk F0 2 σ z) (hpos : 0 < Zf F0 F1 0 σ) :
    Real.log (Zf F0 F1 0 σ) = Real.log (YMFlow.Lib.Gaussian.gZ (EuclideanSpace ℝ ι)) - 1 / 2 * Real.log (hmat F0 σ).det := by
  have hd := (hmat_posDef hc h).det_pos
  have he := Zf_zero_eq F0 F1 hc h
  have hsq : 0 < Real.sqrt (hmat F0 σ).det := Real.sqrt_pos.2 hd
  have hg : YMFlow.Lib.Gaussian.gZ (EuclideanSpace ℝ ι) ≠ 0 := by
    intro h0; rw [he, h0, zero_div] at hpos; exact lt_irrefl _ hpos
  rw [he, Real.log_div hg hsq.ne', Real.log_sqrt hd.le]
  ring

theorem Eexp_split (σ s : ℝ) : Eexp K W Ustar B σ s = (s ^ 2)⁻¹ * gfun K W Ustar B σ +
    ∑ h ∈ Finset.univ.filter (fun h : Fin (q + 1) => (h : ℕ) = 1), wfun K W Ustar B h σ +
      s ^ 2 * ∑ h ∈ Finset.univ.filter (fun h : Fin (q + 1) => 2 ≤ (h : ℕ)), s ^ (2 * (h : ℕ) - 4) *
        wfun K W Ustar B h σ := by
  rw [Eexp, sum_split, add_assoc]
  rfl

theorem tail_sub (s : ℝ) (w0 w1 : Fin (q + 1) → ℝ) :
    s ^ 2 * ∑ h ∈ Finset.univ.filter (fun h : Fin (q + 1) => 2 ≤ (h : ℕ)), s ^ (2 * (h : ℕ) - 4) * (w1 h - w0 h) =
      s ^ 2 * ∑ h ∈ Finset.univ.filter (fun h : Fin (q + 1) => 2 ≤ (h : ℕ)), s ^ (2 * (h : ℕ) - 4) * w1 h -
        s ^ 2 * ∑ h ∈ Finset.univ.filter (fun h : Fin (q + 1) => 2 ≤ (h : ℕ)), s ^ (2 * (h : ℕ) - 4) * w0 h := by
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  simp only [mul_sub]

/-- The difference of the logarithms of the Laplace integrals at `σ` and `0`, in terms of `E` and `I`. -/
theorem log_lap_diff {σ s : ℝ} (h1 : SigOK K W Ustar B H δ C r r' cH σ) (h0 : SigOK K W Ustar B H δ C r r' cH 0)
    (hs : 0 < s) (hI1 : 0 < Iint K W Ustar B H r σ s) (hI0 : 0 < Iint K W Ustar B H r 0 s) :
    -Real.log (laplaceIntV K W Lc r ((s ^ 2)⁻¹) (Vs B σ)) + Real.log (laplaceIntV K W Lc r ((s ^ 2)⁻¹) (Vs B 0)) =
      Eexp K W Ustar B σ s - Eexp K W Ustar B 0 s -
        (Real.log (Iint K W Ustar B H r σ s) - Real.log (Iint K W Ustar B H r 0 s)) := by
  rw [(h1.log_lap hs hI1).2, (h0.log_lap hs hI0).2]
  ring

end YMFlow.M2.Proofs.FixedField.S1
