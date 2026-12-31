module

public import Phi44Eps.Statements.S16.Cost
import Phi44Eps.Proofs.S16.Cost.Kernel
import Phi44Eps.Proofs.S16.Cost.Setting
import Phi44Eps.Proofs.S16.Cost.Start
import Phi44Eps.Proofs.S16.Cost.Step
import Phi44Eps.Proofs.S16.Masses.Main
import Phi44Eps.Proofs.S16.MeanDerivative.Laws
import Phi44Eps.Proofs.S16.Size.Main
import Phi44Eps.Proofs.S16.Slopes.Length
import Phi44Eps.Proofs.S5.FiniteSet.Periodic

/-!
# The growth of the cost (Proposition 16.8(ii))

Paper `paper/phi44eps.tex`, `p.obs.start`(ii), lines 6485 and 6515–6545. The target is `costGrowth`. In `sq_pairing_le` the mean size `E_{R,h}[ς_{r,y}(h_r)]` is at most `C(1 + (r/R)^{(3-α)/2}ς_{R,y}(h))` by
Lemma 16.2(i), and `ς_{R,y}(h) ≤ C e^{c|x-y|/R}ς_{R,x}(h)`. The kernel `Q` has the range `R` and the mass `j ≤ (R/r)^{α(1+Cḡ)}`, so `r^{2α}j² ≤ R^{2α}(R/r)^{4Cḡ}`. This gives the first bound if `N_r < ∞`
(`costOf_growth`). For `r = 4s₀` that is part (i), and the bound of `N_R` by `N_r` gives it for all `r`.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix

namespace Phi44Eps.Proofs

namespace CostBounds

open MobilityBounds

variable {M : ObsModel} {r R : ℝ}

/-- The bound of the mean size, summed against a kernel of the range `R`. -/
private theorem sum_size_le {Q : M.Mat} (hQ : IsConv Q) (hQ0 : ∀ x y, 0 ≤ Q x y) (hR : 0 < R) {c C₂ C₃ D ρ : ℝ} (hc : 0 < c) (hC₂ : 0 < C₂) (hC₃ : 0 < C₃) (hρ : 0 ≤ ρ) {h σ : M.Fld}
    (hσ : ∀ y, σ y ≤ C₂ * (1 + ρ * M.size R y h)) (hs : ∀ x y, M.size R y h ≤ C₃ * Real.exp (c / R * torusNorm (x - y)) * M.size R x h) (hm : mass (c / R) Q ≤ D * mass 0 Q) (x : TorusSite M.N) :
    ∑ y, Q x y * σ y ≤ C₂ * (1 + C₃) * D * mass 0 Q * (1 + ρ * M.size R x h) := by
  have hς : 1 ≤ M.size R x h := one_le_obsSize hR.le x h
  have h1 (y : TorusSite M.N) : Q x y * σ y ≤ C₂ * (1 + C₃) * (1 + ρ * M.size R x h) * (Real.exp (c / R * torusNorm (x - y)) * Q (x - y) 0) := by
    have h2 : 1 ≤ Real.exp (c / R * torusNorm (x - y)) := Real.one_le_exp (mul_nonneg (by positivity) (FiniteSet.torusNorm_nonneg _))
    set E := Real.exp (c / R * torusNorm (x - y))
    have h3 : 1 + ρ * M.size R y h ≤ (1 + C₃) * (1 + ρ * M.size R x h) * E := by
      have h4 := mul_le_mul_of_nonneg_left (hs x y) hρ
      have h5 : 0 ≤ ρ * M.size R x h := mul_nonneg hρ (by linarith)
      have h6 : 0 ≤ ρ * M.size R x h * E := by positivity
      have h7 : 0 ≤ C₃ * E := by positivity
      nlinarith
    rw [← hQ x y]
    calc Q x y * σ y ≤ Q x y * (C₂ * ((1 + C₃) * (1 + ρ * M.size R x h) * E)) := mul_le_mul_of_nonneg_left ((hσ y).trans (mul_le_mul_of_nonneg_left h3 hC₂.le)) (hQ0 x y)
      _ = _ := by ring
  refine (Finset.sum_le_sum fun y _ => h1 y).trans ?_
  have e : ∑ y, Real.exp (c / R * torusNorm (x - y)) * Q (x - y) 0 = mass (c / R) Q := Equiv.sum_comp (Equiv.subLeft x) fun z => Real.exp (c / R * torusNorm z) * Q z 0
  rw [← Finset.mul_sum, e]
  have h8 : 0 ≤ C₂ * (1 + C₃) * (1 + ρ * M.size R x h) := by
    have : 0 ≤ ρ * M.size R x h := mul_nonneg hρ (by linarith)
    positivity
  refine (mul_le_mul_of_nonneg_left hm h8).trans_eq ?_
  ring

/-- `r^{2α}j² ≤ R^{2α}(R/r)^{4b}` for `j ≤ (R/r)^{α(1+b)}`. -/
private theorem rpow_mass_le (hM : M.IsAdmissible) (hr : 0 < r) (hrR : r ≤ R) {b j : ℝ} (hb : 0 ≤ b) (hj0 : 0 ≤ j) (hj : j ≤ (R / r) ^ (M.α * (1 + b))) :
    r ^ (2 * M.α) * j ^ 2 ≤ R ^ (2 * M.α) * (R / r) ^ (4 * b) := by
  have hR := hr.trans_le hrR
  have hq : 1 ≤ R / r := (one_le_div hr).2 hrR
  have hq0 : 0 < R / r := by linarith
  have hα : M.α ≤ 2 := by
    change alphaExp M.ε ≤ 2
    unfold alphaExp
    linarith [hM.ε_le]
  have h1 : j ^ 2 ≤ (R / r) ^ (2 * M.α) * (R / r) ^ (4 * b) := by
    refine (pow_le_pow_left₀ hj0 hj 2).trans ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul hq0.le, ← Real.rpow_add hq0]
    refine Real.rpow_le_rpow_of_exponent_le hq ?_
    push_cast
    nlinarith
  calc r ^ (2 * M.α) * j ^ 2 ≤ r ^ (2 * M.α) * ((R / r) ^ (2 * M.α) * (R / r) ^ (4 * b)) := mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hr.le _)
    _ = _ := by
      rw [← mul_assoc, ← Real.mul_rpow hr.le hq0.le, mul_div_cancel₀ _ hr.ne']

/-- The bound of `N_R` from the bound of the cost of the functionals `K_R^{1/2}u`. -/
private theorem cost_le_of_costOf_le (hR : 0 < R) {ρ A : ℝ} {N : ℝ≥0∞} (hρ : ρ ≤ 1)
    (H : ∀ h u : M.Fld, M.costOf (.ofReal R) h (M.smooth R *ᵥ u) ≤ .ofReal A * N * .ofReal (R ^ (2 * M.α) * ∑ x, (1 + ρ * M.size R x h) * u x ^ 2)) :
    M.cost R ≤ .ofReal (2 * A) * N := by
  refine iSup_le fun h => iSup_le fun u => iSup_le fun hu => ?_
  have h2 : 0 < R ^ (2 * M.α) * M.sizeNormSq R h u := mul_pos (Real.rpow_pos_of_pos hR _) (M.sizeNormSq_pos hR.le h hu)
  refine (ENNReal.div_le_iff (ENNReal.ofReal_pos.2 h2).ne' ENNReal.ofReal_ne_top).2 ((H h u).trans ?_)
  have h3 : R ^ (2 * M.α) * ∑ x, (1 + ρ * M.size R x h) * u x ^ 2 ≤ 2 * (R ^ (2 * M.α) * M.sizeNormSq R h u) := by
    rw [mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hR.le _)
    rw [ObsModel.sizeNormSq, Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    have h4 : 1 ≤ M.size R x h := one_le_obsSize hR.le x h
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    nlinarith
  refine (mul_le_mul_right (ENNReal.ofReal_le_ofReal h3) _).trans_eq ?_
  rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_mul zero_le_two]
  ring

/-- The mean of the size, a case of Lemma 16.2(i). -/
private def MeanSize (C : ℝ) (M : ObsModel) (Rmax : ℝ) : Prop :=
  0 < M.s₀ → ∀ (R : ℝ) (h : M.Fld), 4 * M.s₀ ≤ R → R ≤ Rmax → ∀ s : ℝ, M.s₀ ≤ s → s ≤ R → ∀ x : TorusSite M.N,
    Integrable (fun k => M.size s x k) (M.obsLaw s (.ofReal R) h) ∧ ∫ k, M.size s x k ∂M.obsLaw s (.ofReal R) h ≤ C * (1 + (s / R) ^ ((3 - M.α) / 2) * M.size R x h)

/-- The bound of the cost at the length `R`, if the cost at the length `r` is finite. -/
private theorem exists_costOf_growth {c₁ C₁ C₂ : ℝ} (hc₁ : 0 < c₁) (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) : ∃ A : ℝ, 0 < A ∧ ∀ (M : ObsModel) (gbar Rmax : ℝ), M.IsAdmissible → 0 < gbar → 2 ≤ M.s₀ →
    (∀ u, M.s₀ ≤ u → u ≤ Rmax → |M.d u * M.chi (.ofReal u) - 1| ≤ C₁ * gbar ∧ (∀ x, 0 ≤ M.cov (.ofReal u) x 0) ∧
      ∑ x, M.cov (.ofReal u) x 0 * Real.exp (8 * c₁ * torusNorm x / u) ≤ C₁ * u ^ M.α) →
    MeanSize C₂ M Rmax → ∀ r R, 4 * M.s₀ ≤ r → r ≤ R → R ≤ Rmax → M.cost r ≠ ⊤ → ∀ h u : M.Fld,
      M.costOf (.ofReal R) h (M.smooth R *ᵥ u) ≤
        .ofReal (A * (R / r) ^ (4 * (C₁ * gbar))) * M.cost r * .ofReal (R ^ (2 * M.α) * ∑ x, (1 + (r / R) ^ ((3 - M.α) / 2) * M.size R x h) * u x ^ 2) := by
  obtain ⟨c, hc, D, hD, hker⟩ := exists_kernel_bound hc₁ C₁
  obtain ⟨C₃, hC₃, hshift⟩ := exists_size_shift hc
  refine ⟨C₂ * (1 + C₃) * D, by positivity, fun M gbar Rmax hM hg hs2 hmass hsize r R hr hrR hRm hcost h u => ?_⟩
  have h0 := hM.s₀_pos
  have hr0 : 0 < r := by linarith
  have hR0 := hr0.trans_le hrR
  have hin {t : ℝ} (ht : t ∈ Set.Icc r R) := hmass t (by linarith [ht.1]) (ht.2.trans hRm)
  obtain ⟨Q, hQ, -, hQc, hQ0, hj, hjD⟩ := hker M r R hM (by linarith) hrR fun t ht => (hin ht).2.2
  have hj1 : mass 0 Q ≤ (R / r) ^ (M.α * (1 + C₁ * gbar)) := by
    rw [hj]
    exact mass_le_rpow hM hr0 hrR fun t ht => by linarith [(abs_le.1 (hin ht).1).2]
  have hj0 : 0 ≤ mass 0 Q := hj ▸ (Real.exp_pos _).le
  have hχ (t : ℝ) (ht : t ∈ Set.Icc r R) : M.chi (.ofReal t) ≤ C₁ * R ^ M.α := by
    have ht0 := hr0.trans_le ht.1
    refine (Finset.sum_le_sum fun x _ => ?_).trans ((hin ht).2.2.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ht0.le ht.2 (ObsSlopes.α_pos hM).le) hC₁.le))
    exact le_mul_of_one_le_right ((hin ht).2.1 x) (Real.one_le_exp (div_nonneg (mul_nonneg (by positivity) (FiniteSet.torusNorm_nonneg _)) ht0.le))
  set ρ := (r / R) ^ ((3 - M.α) / 2) with hρ
  have hρ0 : 0 ≤ ρ := Real.rpow_nonneg (div_nonneg hr0.le hR0.le) _
  set S := ∑ x, (1 + ρ * M.size R x h) * u x ^ 2 with hS
  have hterm (x : TorusSite M.N) : 0 ≤ 1 + ρ * M.size R x h := add_nonneg zero_le_one (mul_nonneg hρ0 (zero_le_one.trans (one_le_obsSize hR0.le x h)))
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun x _ => mul_nonneg (hterm x) (sq_nonneg _)
  have hsz (y : TorusSite M.N) := hsize h0 R h (hr.trans hrR) hRm r (by linarith) hrR y
  have hsum (x : TorusSite M.N) := sum_size_le hQc hQ0 hR0 hc hC₂ hC₃ hρ0 (fun y => (hsz y).2) (fun x y => hshift M R h x y hR0) hjD x
  refine iSup₂_le fun F V => iSup₂_le fun hF hV => ?_
  have h1 := sq_pairing_le hM hr hrR hF hχ (fun y => (hsz y).1) hcost hQ hQc hQ0 u
  have h2 : mass 0 Q * ∑ x, u x ^ 2 * ∑ y, Q x y * ∫ k, M.size r y k ∂M.obsLaw r (.ofReal R) h ≤ C₂ * (1 + C₃) * D * S * mass 0 Q ^ 2 := by
    calc _ ≤ mass 0 Q * ∑ x, u x ^ 2 * (C₂ * (1 + C₃) * D * mass 0 Q * (1 + ρ * M.size R x h)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hsum x) (sq_nonneg _)) hj0
      _ = _ := by
          rw [hS, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun x _ => by ring
  have h3 := rpow_mass_le hM hr0 hrR (mul_pos hC₁ hg).le hj0 hj1
  have hN : 0 ≤ (M.cost r).toReal := ENNReal.toReal_nonneg
  have hq : 0 ≤ (R / r) ^ (4 * (C₁ * gbar)) := Real.rpow_nonneg (div_nonneg hR0.le hr0.le) _
  have hRα : 0 ≤ R ^ (2 * M.α) := Real.rpow_nonneg hR0.le _
  have h4 : ((M.smooth R *ᵥ u) ⬝ᵥ M.meanGrad (.ofReal R) F h) ^ 2 / M.energy (.ofReal R) h V V ≤
      C₂ * (1 + C₃) * D * (R / r) ^ (4 * (C₁ * gbar)) * (M.cost r).toReal * (R ^ (2 * M.α) * S) := by
    rw [div_le_iff₀ hV]
    calc _ ≤ (M.cost r).toReal * r ^ (2 * M.α) * M.energy (.ofReal R) h V V * (C₂ * (1 + C₃) * D * S * mass 0 Q ^ 2) :=
          h1.trans (mul_le_mul_of_nonneg_left h2 (mul_nonneg (mul_nonneg hN (Real.rpow_nonneg hr0.le _)) hV.le))
      _ = (M.cost r).toReal * M.energy (.ofReal R) h V V * (C₂ * (1 + C₃) * D * S) * (r ^ (2 * M.α) * mass 0 Q ^ 2) := by ring
      _ ≤ (M.cost r).toReal * M.energy (.ofReal R) h V V * (C₂ * (1 + C₃) * D * S) * (R ^ (2 * M.α) * (R / r) ^ (4 * (C₁ * gbar))) := mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = _ := by ring
  refine (ENNReal.ofReal_le_ofReal h4).trans_eq ?_
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal hcost]

end CostBounds

open CostBounds

/-- **Proposition 16.8(ii), Static growth** (`Phi44Eps.CostGrowth.Stmt`, line 6485). -/
theorem costGrowth : Phi44Eps.CostGrowth.Stmt := by
  refine costSettings_of obsMass (forObsSettings_moment obsNaturalSizeMoments 1 (Q := fun _ C M _ Rmax => MeanSize C M Rmax) fun c₁ C M _ Rmax H hM R h hR hRm s hs hsR x => ?_) costStart
    fun K c₁ C₁ C₂ C₃ hc₁ _ hC₁ hC₂ hC₃ => ?_
  · have hR0 : 0 < R := by linarith
    have hb : M.IsSizedBase Rmax (.ofReal R) h :=
      ⟨⟨⟨⟨ENNReal.ofReal_pos.2 hR0, fun h1 => absurd h1 ENNReal.ofReal_ne_top⟩, (ENNReal.ofReal_lt_ofReal_iff hR0).2 (by linarith)⟩, ENNReal.ofReal_le_ofReal hR⟩, .inl (ENNReal.ofReal_le_ofReal hRm)⟩
    have h1 := H _ h hb s hs (ENNReal.ofReal_le_ofReal hsR) (hsR.trans hRm) x 1 zero_le_one
    simpa only [Real.rpow_one, ENNReal.toReal_ofReal hR0.le] using h1
  · obtain ⟨A, hA, H⟩ := exists_costOf_growth hc₁ hC₁ hC₂
    refine ⟨2 * A + 4 * C₁, by positivity, 1, one_pos, fun M gbar Rmax Rstar εstar hM hRs _ hset hmass hsize hstart => ?_⟩
    have h0 := hM.s₀_pos
    have hg := hset.gbar_pos
    have hs2 : 2 ≤ M.s₀ := hRs.trans hset.Rstar_le
    have hq {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R) : A * (R / r) ^ (4 * (C₁ * gbar)) ≤ A * (R / r) ^ ((2 * A + 4 * C₁) * gbar) := by
      refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le ((one_le_div hr).2 hrR) ?_) hA.le
      nlinarith [mul_pos hA hg]
    have growth {r R : ℝ} (hr : 4 * M.s₀ ≤ r) (hrR : r ≤ R) (hR : R ≤ Rmax) (hN : M.cost r ≠ ⊤) :
        (∀ h u : M.Fld, M.costOf (.ofReal R) h (M.smooth R *ᵥ u) ≤
          .ofReal ((2 * A + 4 * C₁) * (R / r) ^ ((2 * A + 4 * C₁) * gbar)) * M.cost r * .ofReal (R ^ (2 * M.α) * ∑ x, (1 + (r / R) ^ ((3 - M.α) / 2) * M.size R x h) * u x ^ 2)) ∧
        M.cost R ≤ .ofReal ((2 * A + 4 * C₁) * (R / r) ^ ((2 * A + 4 * C₁) * gbar)) * M.cost r := by
      have hr0 : 0 < r := by linarith
      have hR0 := hr0.trans_le hrR
      have hp : 0 ≤ (R / r) ^ ((2 * A + 4 * C₁) * gbar) := Real.rpow_nonneg (div_nonneg hR0.le hr0.le) _
      have h1 := H M gbar Rmax hM hg hs2 hmass hsize r R hr hrR hR hN
      have h2 : A * (R / r) ^ (4 * (C₁ * gbar)) ≤ (2 * A + 4 * C₁) * (R / r) ^ ((2 * A + 4 * C₁) * gbar) := (hq hr0 hrR).trans (mul_le_mul_of_nonneg_right (by linarith) hp)
      have h3 : 2 * (A * (R / r) ^ (4 * (C₁ * gbar))) ≤ (2 * A + 4 * C₁) * (R / r) ^ ((2 * A + 4 * C₁) * gbar) := by
        nlinarith [hq hr0 hrR, mul_nonneg hC₁.le hp]
      refine ⟨fun h u => (h1 h u).trans ?_, (cost_le_of_costOf_le hR0 ?_ h1).trans ?_⟩
      · gcongr
      · refine Real.rpow_le_one (div_nonneg hr0.le hR0.le) ((div_le_one hR0).2 hrR) ?_
        have : M.α ≤ 2 := by
          change alphaExp M.ε ≤ 2
          unfold alphaExp
          linarith [hM.ε_le]
        linarith
      · gcongr
    have hfin {r : ℝ} (hr : 4 * M.s₀ ≤ r) (hR : r ≤ Rmax) : M.cost r < ⊤ := by
      have h1 : M.cost (4 * M.s₀) < ⊤ := hstart.2.trans_lt ENNReal.ofReal_lt_top
      exact (growth le_rfl hr hR h1.ne).2.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top h1)
    intro r R hr hrR hR
    have h1 := hfin hr (hrR.trans hR)
    exact ⟨(growth hr hrR hR h1.ne).1, (growth hr hrR hR h1.ne).2, h1⟩

end Phi44Eps.Proofs
