module

public import Phi44Eps.Statements.S17.SharpJunction
import Phi44Eps.Proofs.S17.Shell.SizeMoment
import Phi44Eps.Proofs.S16.Windows.Size
import Phi44Eps.Proofs.S5.FiniteSet.Periodic

/-!
# Convolutions in the observation weight

Equation (e.junc.conv), paper lines 7184–7194. A weighted Cauchy–Schwarz
inequality gives both estimates. The exponential kernel weight absorbs the
polynomial spatial weight and the change of observation centre.
-/

open MeasureTheory Filter Finset
open scoped ENNReal Matrix Topology

namespace Phi44Eps.Proofs

private theorem weightedSchur {N : ℕ} [NeZero N] {c R D : ℝ} (k b W V : TorusField N)
    (hk : ∀ x, 0 ≤ k x) (hW : ∀ x, 0 ≤ W x) (hV : ∀ x, 0 ≤ V x) (hD : 0 ≤ D)
    (hshift : ∀ x y, W x ≤ D * Real.exp (c * torusNorm (x - y) / (2 * R)) ^ 2 * V y) :
    ∑ x, W x * ((Matrix.circulant k *ᵥ b) x) ^ 2 ≤
      D * kernelNorm c R k ^ 2 * ∑ y, V y * b y ^ 2 := by
  classical
  let a : TorusField N := fun x => k x * Real.exp (c * torusNorm x / (2 * R))
  have ha (x : TorusSite N) : 0 ≤ a x := mul_nonneg (hk x) (Real.exp_pos _).le
  have hm (x : TorusSite N) : ∑ y, a (x - y) = ∑ y, a y :=
    Equiv.sum_comp (Equiv.subLeft x) a
  have hn (y : TorusSite N) : ∑ x, a (x - y) = ∑ x, a x :=
    Equiv.sum_comp (Equiv.subRight y) a
  have hpoint (x : TorusSite N) : W x * ((Matrix.circulant k *ᵥ b) x) ^ 2 ≤
      (∑ y, a y) * ∑ y, a (x - y) * (D * V y * b y ^ 2) := by
    have hcauchy := sum_sq_le_sum_mul_sum_of_sq_le_mul (univ : Finset (TorusSite N))
      (r := fun y => √(W x) * (k (x - y) * b y))
      (f := fun y => a (x - y)) (g := fun y => a (x - y) * (D * V y * b y ^ 2))
      (fun y _ => ha _) (fun y _ => mul_nonneg (ha _) (mul_nonneg (mul_nonneg hD (hV _)) (sq_nonneg _)))
      (fun y _ => by
        rw [mul_pow, Real.sq_sqrt (hW x)]
        dsimp [a]
        calc
          _ ≤ (D * Real.exp (c * torusNorm (x - y) / (2 * R)) ^ 2 * V y) *
              (k (x - y) * b y) ^ 2 := mul_le_mul_of_nonneg_right (hshift x y) (sq_nonneg _)
          _ = _ := by ring)
    rw [← mul_sum, mul_pow, Real.sq_sqrt (hW x), hm x] at hcauchy
    exact hcauchy
  calc
    _ ≤ ∑ x, (∑ y, a y) * ∑ y, a (x - y) * (D * V y * b y ^ 2) :=
      sum_le_sum fun x _ => hpoint x
    _ = _ := by
      rw [← mul_sum, sum_comm]
      simp_rw [← sum_mul, hn]
      rw [← mul_sum]
      simp only [kernelNorm, a]
      rw [show (∑ y, D * V y * b y ^ 2) = D * ∑ y, V y * b y ^ 2 by simp only [mul_sum]; congr 1; ext y; ring]
      ring

private theorem polyExp {c t : ℝ} (hc : 0 < c) (ht : 0 ≤ t) :
    (1 + t) ^ 9 ≤ (max 1 (36 / c)) ^ 9 * Real.exp (c * t / 4) := by
  let A := max 1 (36 / c)
  have hA : 1 ≤ A := le_max_left _ _
  have hAc : 1 ≤ A * (c / 36) := by
    calc 1 = (36 / c) * (c / 36) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  have hp : 1 + t ≤ A * Real.exp (c * t / 36) := by
    calc
      _ ≤ A * (1 + c * t / 36) := by
        have h := mul_le_mul_of_nonneg_right hAc ht
        nlinarith
      _ ≤ _ := mul_le_mul_of_nonneg_left (by simpa only [add_comm] using Real.add_one_le_exp (c * t / 36)) (zero_le_one.trans hA)
  calc
    _ ≤ (A * Real.exp (c * t / 36)) ^ 9 := pow_le_pow_left₀ (by linarith) hp _
    _ = _ := by
      rw [mul_pow, ← Real.exp_nat_mul]
      push_cast
      congr 2
      ring

private theorem logLength {s R d Λ : ℝ} (hs : 0 < s) (hsR : s ≤ R)
    (hd : 0 ≤ d) (hΛ : 1 ≤ Λ) (hlog : Real.log (R / s) ≤ Λ) :
    √(Real.log (Real.exp 1 + d / s)) ≤ (Real.exp 1 + 1) * Λ * (1 + d / R) := by
  have hR := hs.trans_le hsR
  have hdR : 0 ≤ d / R := div_nonneg hd hR.le
  have hr : 1 ≤ R / s := (one_le_div hs).2 hsR
  have hl : Real.exp 1 + d / s ≤ R / s * (Real.exp 1 + d / R) := by
    rw [mul_add, show R / s * (d / R) = d / s by field_simp]
    exact add_le_add_left (le_mul_of_one_le_left (Real.exp_pos _).le hr) _
  have hex : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
  have h1 := (Real.log_le_log (add_pos_of_pos_of_nonneg (Real.exp_pos _) (div_nonneg hd hs.le)) hl)
  rw [Real.log_mul (div_pos hR hs).ne' (add_pos_of_pos_of_nonneg (Real.exp_pos _) hdR).ne'] at h1
  have h2 := Real.log_le_sub_one_of_pos (add_pos_of_pos_of_nonneg (Real.exp_pos 1) hdR)
  have h3 : Real.log (Real.exp 1 + d / s) ≤ Λ + Real.exp 1 + d / R := by linarith
  have h4 : 1 ≤ Λ + Real.exp 1 + d / R := by linarith
  have h5 : √(Real.log (Real.exp 1 + d / s)) ≤ Λ + Real.exp 1 + d / R := by
    apply Real.sqrt_le_iff.2
    exact ⟨by linarith, h3.trans (by nlinarith [mul_nonneg (sub_nonneg.mpr h4) (show 0 ≤ Λ + Real.exp 1 + d / R by linarith)])⟩
  refine h5.trans ?_
  have h6 := mul_le_mul_of_nonneg_right hΛ (show 0 ≤ Real.exp 1 + 1 by positivity)
  have h7 := mul_le_mul_of_nonneg_right (show 1 ≤ (Real.exp 1 + 1) * Λ by nlinarith) hdR
  nlinarith

private theorem spatialShift {N : ℕ} [NeZero N] {R : ℝ} (hR : 0 < R)
    (x y x₀ : TorusSite N) :
    1 + torusNorm (x - x₀) / R ≤ (1 + torusNorm (x - y) / R) * (1 + torusNorm (y - x₀) / R) := by
  have h := FiniteSet.torusNorm_add_le (x - y) (y - x₀)
  rw [show x - y + (y - x₀) = x - x₀ by abel] at h
  have h' := div_le_div_of_nonneg_right h hR.le
  rw [add_div] at h'
  nlinarith [mul_nonneg (div_nonneg (show 0 ≤ torusNorm (x - y) from norm_nonneg _) hR.le)
    (div_nonneg (show 0 ≤ torusNorm (y - x₀) from norm_nonneg _) hR.le)]

private theorem measurableSize (M : ObsModel) (s : ℝ) (x : TorusSite M.N) :
    Measurable (M.size s x) := by
  unfold ObsModel.size obsSize
  apply Measurable.const_add
  apply Measurable.iSup
  intro z
  have h : Measurable fun k : M.Fld => |k z| := continuous_abs.measurable.comp (measurable_pi_apply z)
  exact (h.const_mul _).div_const _

/-- Both convolution inequalities of (e.junc.conv), lines 7192–7193. -/
public theorem weightedConvolution : WeightedConvolution.Stmt := by
  intro K
  filter_upwards [Shell.sizeFirstMoment K, Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with c
    ⟨Csize, hCsize, gb0, hgb0, Hsize⟩ hc
  have hc0 := hc.1
  let A := max 1 (36 / c)
  let E := Real.exp 1 + 2
  let D := E * max 1 Csize * A ^ 18
  have hA : 1 ≤ A := le_max_left _ _
  have hA0 : 0 ≤ A := zero_le_one.trans hA
  have hE : 1 ≤ E := by dsimp [E]; linarith [Real.exp_pos 1]
  have hD : 0 < D := by positivity
  refine ⟨D, hD, ?_⟩
  obtain ⟨Rs, Hsize⟩ := eventually_atTop.1 Hsize
  refine ⟨max 1 Rs, ?_⟩
  have hsmall := forJunctionConstants_small hgb0
  unfold ForJunctionConstants at hsmall
  filter_upwards [hsmall] with k hk
  filter_upwards [hk, eventually_ge_atTop (1 : ℝ)] with Λ hΛ hΛ1 Rstar hRs
  obtain ⟨εstar, hεstar, Hsize⟩ := Hsize Rstar ((le_max_right _ _).trans hRs)
  refine ⟨εstar, hεstar, ?_⟩
  intro M Rmax hM R s h x₀ ker hs hsR hR hbase hk0
  have hgb : (JunctionConstants.gbar ⟨k, Λ, M.s₀⟩) ≤ gb0 := by
    obtain ⟨s₀, H⟩ := hΛ.exists
    exact H.1.2
  have hsize := Hsize M _ Rmax hgb hM
  have hMs : 1 ≤ M.s₀ := (le_max_left _ _).trans (hRs.trans hM.Rstar_le)
  have hs0 : 0 < s := by linarith
  have hR0 : 0 < R := hs0.trans_le hsR
  have hker (x : TorusSite M.N) : 0 ≤ ker x := hk0 x
  let P : TorusSite M.N → ℝ := fun x => 1 + torusNorm (x - x₀) / R
  let w : M.Fld → TorusSite M.N → ℝ := fun u x => P x ^ 8 * M.size s x u
  have hP (x : TorusSite M.N) : 1 ≤ P x := le_add_of_nonneg_right (div_nonneg (norm_nonneg _) hR0.le)
  have hP0 (x : TorusSite M.N) : 0 ≤ P x := zero_le_one.trans (hP x)
  have hw (u : M.Fld) (x : TorusSite M.N) : 0 ≤ w u x :=
    mul_nonneg (pow_nonneg (hP0 x) _) (zero_le_one.trans (one_le_obsSize hs0.le x u))
  have hD₁ : E * A ^ 9 ≤ D := by
    have hh : A ^ (9 : ℕ) ≤ A ^ (18 : ℕ) := pow_le_pow_right₀ hA (by norm_num)
    exact (mul_le_mul_of_nonneg_left hh (zero_le_one.trans hE)).trans (by
      dsimp [D]; rw [mul_right_comm]; exact le_mul_of_one_le_right (by positivity) (le_max_left _ _))
  constructor
  · intro hlog f
    have hshift (u : M.Fld) (x y : TorusSite M.N) :
        w u x ≤ (D * Λ) * Real.exp (c * torusNorm (x - y) / (2 * R)) ^ 2 * w u y := by
      let t := torusNorm (x - y) / R
      have ht : 0 ≤ t := div_nonneg (norm_nonneg _) hR0.le
      have hsp := spatialShift hR0 x y x₀
      have hsz := (obsSizeShift M.N M.ε s u x y hs0).1
      change M.size s x u ≤ _ * M.size s y u at hsz
      have hszy : 0 ≤ M.size s y u := zero_le_one.trans (one_le_obsSize hs0.le y u)
      have hlog' := logLength hs0 hsR (show 0 ≤ torusNorm (x - y) from norm_nonneg _) hΛ1 hlog
      have hh := hsz.trans (mul_le_mul_of_nonneg_right hlog' hszy)
      have hpow : P x ^ 8 ≤ ((1 + t) * P y) ^ 8 := pow_le_pow_left₀ (hP0 x) hsp _
      have hpex := polyExp hc0 ht
      have he : Real.exp (c * t / 4) ≤ Real.exp (c * torusNorm (x - y) / (2 * R)) ^ 2 := by
        rw [← Real.exp_nat_mul, Real.exp_le_exp]
        push_cast
        dsimp [t]
        have h : 0 ≤ c * (torusNorm (x - y) / R) := mul_nonneg hc0.le ht
        convert mul_le_mul_of_nonneg_right (show (1 / 4 : ℝ) ≤ 1 by norm_num) h using 1 <;> ring
      calc
        _ ≤ ((1 + t) * P y) ^ 8 * ((Real.exp 1 + 1) * Λ * (1 + t) * M.size s y u) :=
          mul_le_mul hpow hh (zero_le_one.trans (one_le_obsSize hs0.le x u)) (by positivity)
        _ = ((Real.exp 1 + 1) * Λ) * (1 + t) ^ 9 * w u y := by dsimp [w]; ring
        _ ≤ E * Λ * (A ^ 9 * Real.exp (c * t / 4)) * w u y := by
          have hE' : Real.exp 1 + 1 ≤ E := by dsimp [E]; linarith
          gcongr
        _ ≤ _ := by
          calc
            _ = (E * A ^ 9) * Λ * Real.exp (c * t / 4) * w u y := by ring
            _ ≤ _ := by gcongr
    have hpoint (u : M.Fld) := weightedSchur ker (f u) (w u) (w u) hker (hw u) (hw u)
      (show 0 ≤ D * Λ by positivity) (hshift u)
    unfold ObsModel.weightedSq
    calc
      _ ≤ ∫⁻ u, ENNReal.ofReal ((D * Λ * kernelNorm c R ker ^ 2) * ∑ x, w u x * f u x ^ 2) ∂M.obsLaw s (.ofReal R) h :=
        lintegral_mono fun u => ENNReal.ofReal_le_ofReal (hpoint u)
      _ ≤ _ := by
        simp_rw [ENNReal.ofReal_mul (show 0 ≤ D * Λ * kernelNorm c R ker ^ 2 by positivity)]
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  · intro b
    let V : TorusField M.N := fun x => Real.exp (2 * (c / 8) * torusNorm (x - x₀) / R)
    let W : TorusField M.N := fun x => P x ^ 9
    have hmean (x : TorusSite M.N) :
        ∫⁻ u, ENNReal.ofReal (M.size s x u) ∂M.obsLaw s (.ofReal R) h ≤
          ENNReal.ofReal (E * max 1 Csize * Λ * P x) := by
      apply (hsize R s h x hs hsR hR).trans
      have hsh := (obsSizeShift M.N M.ε R h x x₀ hR0).1
      change M.size R x h ≤ _ * M.size R x₀ h at hsh
      have hlog : Real.log (R / R) ≤ (1 : ℝ) := by rw [div_self hR0.ne', Real.log_one]; norm_num
      have hg := logLength hR0 le_rfl (show 0 ≤ torusNorm (x - x₀) from norm_nonneg _) (le_refl 1) hlog
      rw [mul_one] at hg
      have hz := hsh.trans (mul_le_mul hg hbase (zero_le_one.trans (one_le_obsSize hR0.le x₀ h)) (mul_nonneg (by positivity) (hP0 x)))
      apply ENNReal.ofReal_le_ofReal
      have h1 : 1 ≤ Λ * P x := one_le_mul_of_one_le_of_one_le hΛ1 (hP x)
      have h2 : 1 + M.size R x h ≤ E * Λ * P x := by
        dsimp [E]
        nlinarith only [hz, h1]
      calc _ ≤ max 1 Csize * (E * Λ * P x) := mul_le_mul (le_max_right _ _) h2
                (add_nonneg zero_le_one (zero_le_one.trans (one_le_obsSize hR0.le x h))) (by positivity)
           _ = _ := by ring
    have hshift (x y : TorusSite M.N) :
        W x ≤ A ^ 18 * Real.exp (c * torusNorm (x - y) / (2 * R)) ^ 2 * V y := by
      let t := torusNorm (x - y) / R
      let d := torusNorm (y - x₀) / R
      have ht : 0 ≤ t := div_nonneg (norm_nonneg _) hR0.le
      have hd : 0 ≤ d := div_nonneg (norm_nonneg _) hR0.le
      have hsp := spatialShift hR0 x y x₀
      calc
        _ ≤ ((1 + t) * (1 + d)) ^ 9 := pow_le_pow_left₀ (hP0 x) hsp _
        _ = (1 + t) ^ 9 * (1 + d) ^ 9 := mul_pow _ _ _
        _ ≤ (A ^ 9 * Real.exp (c * t / 4)) * (A ^ 9 * Real.exp (c * d / 4)) := by
          exact mul_le_mul (polyExp hc0 ht) (polyExp hc0 hd) (by positivity) (by positivity)
        _ = A ^ 18 * Real.exp (c * t / 4) * V y := by
          dsimp [V, d]
          rw [show (2 * (c / 8) * torusNorm (y - x₀) / R) = c * (torusNorm (y - x₀) / R) / 4 by ring]
          ring
        _ ≤ _ := by
          gcongr
          rw [← Real.exp_nat_mul, Real.exp_le_exp]
          push_cast
          dsimp [t]
          have h : 0 ≤ c * (torusNorm (x - y) / R) := mul_nonneg hc0.le ht
          convert mul_le_mul_of_nonneg_right (show (1 / 4 : ℝ) ≤ 1 by norm_num) h using 1 <;> ring
    let g := Matrix.circulant ker *ᵥ b
    have hg (x : TorusSite M.N) : 0 ≤ P x ^ 8 * g x ^ 2 := by positivity
    have hpoint := weightedSchur ker b W V hker (fun x => pow_nonneg (hP0 x) _)
      (fun x => (Real.exp_pos _).le) (pow_nonneg hA0 _) hshift
    unfold ObsModel.weightedSq
    calc
      _ = ∑ x, ENNReal.ofReal (P x ^ 8 * g x ^ 2) *
          ∫⁻ u, ENNReal.ofReal (M.size s x u) ∂M.obsLaw s (.ofReal R) h := by
        have hterm (u : M.Fld) (x : TorusSite M.N) :
            (1 + torusNorm (x - x₀) / R) ^ 8 * M.size s x u * g x ^ 2 =
              (P x ^ 8 * g x ^ 2) * M.size s x u := by dsimp [P]; ring
        change (∫⁻ u, ENNReal.ofReal (∑ x, (1 + torusNorm (x - x₀) / R) ^ 8 * M.size s x u * g x ^ 2) ∂M.obsLaw s (.ofReal R) h) = _
        simp_rw [hterm]
        have hsum (u : M.Fld) : ENNReal.ofReal (∑ x, (P x ^ 8 * g x ^ 2) * M.size s x u) =
            ∑ x, ENNReal.ofReal (P x ^ 8 * g x ^ 2) * ENNReal.ofReal (M.size s x u) := by
          rw [ENNReal.ofReal_sum_of_nonneg (f := fun x => (P x ^ 8 * g x ^ 2) * M.size s x u) (fun x _ => mul_nonneg (hg x) (zero_le_one.trans (one_le_obsSize hs0.le x u)))]
          exact sum_congr rfl fun x _ => ENNReal.ofReal_mul (hg x)
        simp_rw [hsum]
        rw [lintegral_finsetSum _ (f := fun x u => ENNReal.ofReal (P x ^ 8 * g x ^ 2) * ENNReal.ofReal (M.size s x u)) (fun x _ => measurable_const.mul (measurableSize M s x).ennreal_ofReal)]
        exact sum_congr rfl fun x _ => lintegral_const_mul _ (measurableSize M s x).ennreal_ofReal
      _ ≤ ∑ x, ENNReal.ofReal (P x ^ 8 * g x ^ 2) * ENNReal.ofReal (E * max 1 Csize * Λ * P x) :=
        sum_le_sum fun x _ => mul_le_mul_right (hmean x) _
      _ = ENNReal.ofReal ((E * max 1 Csize * Λ) * ∑ x, W x * g x ^ 2) := by
        simp_rw [← ENNReal.ofReal_mul (hg _)]
        rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ => mul_nonneg (hg x) (mul_nonneg (by positivity) (hP0 x))), mul_sum]
        congr 1
        apply sum_congr rfl
        intro x _
        dsimp [W]
        ring
      _ ≤ _ := by
        apply ENNReal.ofReal_le_ofReal
        calc
          _ ≤ (E * max 1 Csize * Λ) * (A ^ 18 * kernelNorm c R ker ^ 2 * ∑ x, V x * b x ^ 2) :=
            mul_le_mul_of_nonneg_left hpoint (by positivity)
          _ = _ := by dsimp [D, V, starNormSq]; ring

end Phi44Eps.Proofs
