module

public import YMFlow.M2.Proofs.Halving.Trip
import YMFlow.Lib.Misc.Misc01

/-!
# x.halving: Steps 3-4 for one sample (10:308-334)

For a field `Y` (a sample of `X_{m'}`) and slot coefficients `a_s = ∇ψ_s + t_s` with `t_s` small
(`|t_s| ≤ α`) and slowly varying (`|t_s(y,i) - t_s(x,i)| ≤ λ|x-y|`), the pairing `D³𝓡(Y)[a₀,a₁,a₂]` is
at most the errors of l.gauge and of l.localisation plus
`Σ_{f∈Y} αλ²(log β)^8 ‖D³𝓡(Y)‖_{f,0}`. The hypotheses are bundled in `DetHyp`; the gauge errors are a
hypothesis `gauge` (l.gauge on the good event), the row sums `KR` (l.localisation `Bound`) and `F`
(`Far`, with the weight `(1+|f-f₁|)(1+|f-f₂|)`).
-/

public section

noncomputable section

open MeasureTheory
open scoped ENNReal NNReal

namespace YMFlow.M2.Proofs.Halving

open YMFlow YMFlow.M2

variable {N : ℕ}

/-- The hypotheses of the deterministic Steps 3-4. -/
structure DetHyp {β : ℝ} (R : WeaklyLocal N β) (Y : Field ℤ (Lie N)) (X0 X1 X2 : Lie N)
    (a0 a1 a2 t0 t1 t2 : Link ℤ → ℝ) (ψ0 ψ1 ψ2 : Pt ℤ → ℝ) (Ys : Finset (Link ℤ))
    (Y' : Set (Link ℤ)) (G α Lip Gg : ℝ) (S1 T1 KR F ag : ℝ≥0∞) : Prop where
  hX0 : ‖X0‖ ≤ 1
  hX1 : ‖X1‖ ≤ 1
  hX2 : ‖X2‖ ≤ 1
  bas : ∀ (f0 : Link ℤ) (p : Link ℤ × Link ℤ), ‖R.deriv Y ![f0, p.1, p.2] ![X0, X1, X2]‖ₑ ≤
    coordDerivMax (fun Zs => R.deriv Y ![f0, p.1, p.2] Zs)
  dec0 : ∀ f, a0 f = grad ψ0 f + t0 f
  dec1 : ∀ f, a1 f = grad ψ1 f + t1 f
  dec2 : ∀ f, a2 f = grad ψ2 f + t2 f
  a0le : ∀ f, |a0 f| ≤ G
  a1le : ∀ f, |a1 f| ≤ G
  a2le : ∀ f, |a2 f| ≤ G
  t0le : ∀ f, |t0 f| ≤ α
  t1le : ∀ f, |t1 f| ≤ α
  t2le : ∀ f, |t2 f| ≤ α
  lip1 : ∀ (x y : Pt ℤ) (i : Dir), |t1 (y, i) - t1 (x, i)| ≤ Lip * pdist x y
  lip2 : ∀ (x y : Pt ℤ) (i : Dir), |t2 (y, i) - t2 (x, i)| ≤ Lip * pdist x y
  α0 : 0 ≤ α
  Lip0 : 0 ≤ Lip
  hGg : G + 2 * α ≤ Gg
  sumS1 : ∑' f, ENNReal.ofReal |a1 f| ≤ S1
  S1fin : S1 ≠ ⊤
  sumT1 : ∑' f, Y'ᶜ.indicator (fun f => ENNReal.ofReal |a1 f|) f ≤ T1
  sub : ∀ f ∈ Y', f ∈ Ys
  sep : ∀ f ∈ Y', ∀ g, g ∉ Ys → g ∉ nearLinks β f
  rowKR : ∀ f0, ∑' p : Link ℤ × Link ℤ, tau R Y f0 p.1 p.2 ≤ KR
  KRfin : KR ≠ ⊤
  rowF : ∀ f0, ∑' p : Link ℤ × Link ℤ,
    ENNReal.ofReal ((1 + (ldist f0 p.1 : ℝ)) * (1 + (ldist f0 p.2 : ℝ))) * tauFar R Y f0 p.1 p.2 ≤ F
  gauge : ∀ f ∈ Ys, ∀ Z0 Z1 Z2 : Lie N, ‖Z0‖ ≤ 1 → ‖Z1‖ ≤ 1 → ‖Z2‖ ≤ 1 →
    ∀ (b : Link ℤ → ℝ) (ψ : Pt ℤ → ℝ), (∀ g, |b g| ≤ Gg) → (∀ g, |grad ψ g| ≤ Gg) →
      ‖∑' p : Link ℤ × Link ℤ, b p.1 * grad ψ p.2 * R.deriv Y ![f, p.1, p.2] ![Z0, Z1, Z2]‖ₑ ≤ ag

section Inner

variable {β : ℝ} (R : WeaklyLocal N β) (Y : Field ℤ (Lie N))

theorem enorm_inner_le {Z0 Z1 Z2 : Lie N} (h0 : ‖Z0‖ ≤ 1) (h1 : ‖Z1‖ ≤ 1) (h2 : ‖Z2‖ ≤ 1)
    (b c : Link ℤ → ℝ) (f : Link ℤ) :
    ‖∑' p : Link ℤ × Link ℤ, b p.1 * c p.2 * R.deriv Y ![f, p.1, p.2] ![Z0, Z1, Z2]‖ₑ ≤
      ∑' p : Link ℤ × Link ℤ, ENNReal.ofReal |b p.1| * ENNReal.ofReal |c p.2| *
        tau R Y f p.1 p.2 := by
  refine enorm_tsum_le_tsum_enorm.trans (ENNReal.tsum_le_tsum fun p => ?_)
  rw [enorm_mul, enorm_mul, Real.enorm_eq_ofReal_abs, Real.enorm_eq_ofReal_abs]
  gcongr
  exact enorm_deriv_le_tau R Y h0 h1 h2 _ _ _

theorem inner_le_KR {Z0 Z1 Z2 : Lie N} (h0 : ‖Z0‖ ≤ 1) (h1 : ‖Z1‖ ≤ 1) (h2 : ‖Z2‖ ≤ 1)
    {b c : Link ℤ → ℝ} {B C' : ℝ} {KR : ℝ≥0∞} (hb : ∀ g, |b g| ≤ B) (hc : ∀ g, |c g| ≤ C')
    (f : Link ℤ) (hR : ∑' p : Link ℤ × Link ℤ, tau R Y f p.1 p.2 ≤ KR) :
    ‖∑' p : Link ℤ × Link ℤ, b p.1 * c p.2 * R.deriv Y ![f, p.1, p.2] ![Z0, Z1, Z2]‖ₑ ≤
      ENNReal.ofReal B * ENNReal.ofReal C' * KR := by
  refine (enorm_inner_le R Y h0 h1 h2 b c f).trans ?_
  calc ∑' p : Link ℤ × Link ℤ, ENNReal.ofReal |b p.1| * ENNReal.ofReal |c p.2| * tau R Y f p.1 p.2
      ≤ ∑' p : Link ℤ × Link ℤ, ENNReal.ofReal B * ENNReal.ofReal C' * tau R Y f p.1 p.2 :=
        ENNReal.tsum_le_tsum fun p => by
          gcongr
          · exact hb _
          · exact hc _
    _ = ENNReal.ofReal B * ENNReal.ofReal C' * ∑' p : Link ℤ × Link ℤ, tau R Y f p.1 p.2 :=
        ENNReal.tsum_mul_left
    _ ≤ _ := by gcongr

theorem one_le_weight (f g g' : Link ℤ) :
    (1 : ℝ≥0∞) ≤ ENNReal.ofReal ((1 + (ldist f g : ℝ)) * (1 + (ldist f g' : ℝ))) := by
  rw [← ENNReal.ofReal_one]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 : (1 : ℝ) ≤ 1 + (ldist f g : ℝ) := le_add_of_nonneg_right (Nat.cast_nonneg _)
  have h2 : (1 : ℝ) ≤ 1 + (ldist f g' : ℝ) := le_add_of_nonneg_right (Nat.cast_nonneg _)
  nlinarith

/-- If `c` vanishes on `Y(f)`, only the far terms contribute. -/
theorem inner_far_le {Z0 Z1 Z2 : Lie N} (h0 : ‖Z0‖ ≤ 1) (h1 : ‖Z1‖ ≤ 1) (h2 : ‖Z2‖ ≤ 1)
    {b c : Link ℤ → ℝ} {B C' : ℝ} {F : ℝ≥0∞} (hb : ∀ g, |b g| ≤ B) (hc : ∀ g, |c g| ≤ C')
    (f : Link ℤ) (hcf : ∀ g, c g ≠ 0 → g ∉ nearLinks β f)
    (hF : ∑' p : Link ℤ × Link ℤ, ENNReal.ofReal ((1 + (ldist f p.1 : ℝ)) * (1 + (ldist f p.2 : ℝ))) *
      tauFar R Y f p.1 p.2 ≤ F) :
    ‖∑' p : Link ℤ × Link ℤ, b p.1 * c p.2 * R.deriv Y ![f, p.1, p.2] ![Z0, Z1, Z2]‖ₑ ≤
      ENNReal.ofReal B * ENNReal.ofReal C' * F := by
  refine (enorm_inner_le R Y h0 h1 h2 b c f).trans ?_
  calc ∑' p : Link ℤ × Link ℤ, ENNReal.ofReal |b p.1| * ENNReal.ofReal |c p.2| * tau R Y f p.1 p.2
      ≤ ∑' p : Link ℤ × Link ℤ, ENNReal.ofReal B * ENNReal.ofReal C' *
          (ENNReal.ofReal ((1 + (ldist f p.1 : ℝ)) * (1 + (ldist f p.2 : ℝ))) *
            tauFar R Y f p.1 p.2) :=
        ENNReal.tsum_le_tsum fun p => by
          by_cases hp : c p.2 = 0
          · simp [hp]
          · rw [tau_eq_far R Y (Or.inr (hcf _ hp))]
            gcongr
            · exact hb _
            · exact hc _
            · calc tauFar R Y f p.1 p.2 = 1 * tauFar R Y f p.1 p.2 := (one_mul _).symm
                _ ≤ _ := by gcongr; exact one_le_weight f p.1 p.2
    _ = ENNReal.ofReal B * ENNReal.ofReal C' * _ := ENNReal.tsum_mul_left
    _ ≤ _ := by gcongr

/-- **The main term**: the arguments `u_s` with `|u_s(g)| ≤ λ|f - g|`. -/
theorem inner_main_le {X0 X1 X2 : Lie N} (h0 : ‖X0‖ ≤ 1) (h1 : ‖X1‖ ≤ 1) (h2 : ‖X2‖ ≤ 1)
    (hbas : ∀ (f0 : Link ℤ) (p : Link ℤ × Link ℤ), ‖R.deriv Y ![f0, p.1, p.2] ![X0, X1, X2]‖ₑ ≤
      coordDerivMax (fun Zs => R.deriv Y ![f0, p.1, p.2] Zs))
    {u1 u2 : Link ℤ → ℝ} {Lip : ℝ} {F : ℝ≥0∞} (hL : 0 ≤ Lip) (f : Link ℤ)
    (hu1 : ∀ g, |u1 g| ≤ Lip * ldist f g) (hu2 : ∀ g, |u2 g| ≤ Lip * ldist f g)
    (hF : ∑' p : Link ℤ × Link ℤ, ENNReal.ofReal ((1 + (ldist f p.1 : ℝ)) * (1 + (ldist f p.2 : ℝ))) *
      tauFar R Y f p.1 p.2 ≤ F) :
    ‖∑' p : Link ℤ × Link ℤ, u1 p.1 * u2 p.2 * R.deriv Y ![f, p.1, p.2] ![X0, X1, X2]‖ₑ ≤
      ENNReal.ofReal (Lip ^ 2 * (Real.log β ^ 4) ^ 2) * wlRowNorm R 2 Y f 0 +
        ENNReal.ofReal (Lip ^ 2) * F := by
  set r : ℝ := Real.log β ^ 4
  refine enorm_tsum_le_tsum_enorm.trans ?_
  rw [← rowWl_eq, ← ENNReal.tsum_mul_left]
  have hterm : ∀ p : Link ℤ × Link ℤ,
      ‖u1 p.1 * u2 p.2 * R.deriv Y ![f, p.1, p.2] ![X0, X1, X2]‖ₑ ≤
        ENNReal.ofReal (Lip ^ 2 * r ^ 2) * coordDerivMax (fun Zs => R.deriv Y ![f, p.1, p.2] Zs) +
          ENNReal.ofReal (Lip ^ 2) * (ENNReal.ofReal ((1 + (ldist f p.1 : ℝ)) *
            (1 + (ldist f p.2 : ℝ))) * tauFar R Y f p.1 p.2) := by
    intro p
    rw [enorm_mul, enorm_mul, Real.enorm_eq_ofReal_abs, Real.enorm_eq_ofReal_abs]
    have d1 : (0 : ℝ) ≤ ldist f p.1 := Nat.cast_nonneg _
    have d2 : (0 : ℝ) ≤ ldist f p.2 := Nat.cast_nonneg _
    by_cases hn : p.1 ∈ nearLinks β f ∧ p.2 ∈ nearLinks β f
    · refine le_trans ?_ le_self_add
      have e1 : |u1 p.1| ≤ Lip * r := (hu1 _).trans (mul_le_mul_of_nonneg_left hn.1 hL)
      have e2 : |u2 p.2| ≤ Lip * r := (hu2 _).trans (mul_le_mul_of_nonneg_left hn.2 hL)
      calc ENNReal.ofReal |u1 p.1| * ENNReal.ofReal |u2 p.2| *
            ‖R.deriv Y ![f, p.1, p.2] ![X0, X1, X2]‖ₑ
          ≤ ENNReal.ofReal (Lip * r) * ENNReal.ofReal (Lip * r) *
              coordDerivMax (fun Zs => R.deriv Y ![f, p.1, p.2] Zs) := by
            gcongr
            exact hbas f p
        _ = _ := by
            rw [← ENNReal.ofReal_mul (by have := abs_nonneg (u1 p.1); linarith)]
            congr 2; ring
    · refine le_trans ?_ le_add_self
      have hor : p.1 ∉ nearLinks β f ∨ p.2 ∉ nearLinks β f := by tauto
      calc ENNReal.ofReal |u1 p.1| * ENNReal.ofReal |u2 p.2| *
            ‖R.deriv Y ![f, p.1, p.2] ![X0, X1, X2]‖ₑ
          ≤ ENNReal.ofReal (Lip * ldist f p.1) * ENNReal.ofReal (Lip * ldist f p.2) *
              tauFar R Y f p.1 p.2 := by
            gcongr
            · exact hu1 _
            · exact hu2 _
            · rw [← tau_eq_far R Y hor]; exact enorm_deriv_le_tau R Y h0 h1 h2 _ _ _
        _ ≤ _ := by
            have hw : Lip * (ldist f p.1 : ℝ) * (Lip * ldist f p.2) ≤
                Lip ^ 2 * ((1 + (ldist f p.1 : ℝ)) * (1 + (ldist f p.2 : ℝ))) := by
              have e : Lip * (ldist f p.1 : ℝ) * (Lip * ldist f p.2) =
                  Lip ^ 2 * ((ldist f p.1 : ℝ) * ldist f p.2) := by ring
              rw [e]; exact mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg _)
            rw [← ENNReal.ofReal_mul (by positivity), ← mul_assoc (ENNReal.ofReal (Lip ^ 2)),
              ← ENNReal.ofReal_mul (by positivity)]
            gcongr ENNReal.ofReal ?_ * _
  refine (ENNReal.tsum_le_tsum hterm).trans ?_
  rw [ENNReal.tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]
  gcongr

end Inner

/-- The gradient of the affine function `y ↦ Σ_k y_k c_k` is `c` on every link. -/
theorem grad_affine (c : Dir → ℝ) (e : Link ℤ) :
    grad (fun y : Pt ℤ => ∑ k, (y k : ℝ) * c k) e = c e.2 := by
  unfold grad Link.tgt
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single e.2]
  · simp [Lib.Misc.unit_apply]; ring
  · intro k _ hk; simp [Lib.Misc.unit_apply, hk]
  · simp

theorem grad_add_real (ψ ψ' : Pt ℤ → ℝ) (e : Link ℤ) : grad (ψ + ψ') e = grad ψ e + grad ψ' e := by
  simp only [grad, Pi.add_apply]; ring

theorem tsum_single_le (f : Link ℤ) (v : ℝ) :
    ∑' g, ENNReal.ofReal |(Pi.single f v : Link ℤ → ℝ) g| ≤ ENNReal.ofReal |v| := by
  rw [tsum_eq_single f fun g hg => by simp [hg]]
  simp

/-- `Σ_f |a(f)| q(f) ≤ S₁c₁ + T₁c₂` if `q ≤ c₁` on `Y'` and `q ≤ c₂` everywhere. -/
theorem sum_split_le {a : Link ℤ → ℝ} {q : Link ℤ → ℝ≥0∞} {Y' : Set (Link ℤ)} {S1 T1 c1 c2 : ℝ≥0∞}
    (hS : ∑' f, ENNReal.ofReal |a f| ≤ S1)
    (hT : ∑' f, Y'ᶜ.indicator (fun f => ENNReal.ofReal |a f|) f ≤ T1)
    (h1 : ∀ f ∈ Y', q f ≤ c1) (h2 : ∀ f, q f ≤ c2) :
    ∑' f, ENNReal.ofReal |a f| * q f ≤ S1 * c1 + T1 * c2 := by
  have hpt : ∀ f, ENNReal.ofReal |a f| * q f ≤
      ENNReal.ofReal |a f| * c1 + Y'ᶜ.indicator (fun f => ENNReal.ofReal |a f|) f * c2 := by
    intro f
    by_cases hf : f ∈ Y'
    · rw [Set.indicator_of_notMem (by simpa using hf), zero_mul, add_zero]
      gcongr; exact h1 f hf
    · rw [Set.indicator_of_mem (by simpa using hf)]
      exact le_add_left (by gcongr; exact h2 f)
  refine (ENNReal.tsum_le_tsum hpt).trans ?_
  rw [ENNReal.tsum_add, ENNReal.tsum_mul_right, ENNReal.tsum_mul_right]
  gcongr

section Steps

variable {β : ℝ} {R : WeaklyLocal N β} {Y : Field ℤ (Lie N)} {X0 X1 X2 : Lie N}
  {a0 a1 a2 t0 t1 t2 : Link ℤ → ℝ} {ψ0 ψ1 ψ2 : Pt ℤ → ℝ} {Ys : Finset (Link ℤ)} {Y' : Set (Link ℤ)}
  {G α Lip Gg : ℝ} {S1 T1 KR F ag : ℝ≥0∞}

theorem DetHyp.G0 (h : DetHyp R Y X0 X1 X2 a0 a1 a2 t0 t1 t2 ψ0 ψ1 ψ2 Ys Y' G α Lip Gg S1 T1 KR F ag) :
    0 ≤ G := (abs_nonneg _).trans (h.a0le (0, 0))

theorem DetHyp.G_le (h : DetHyp R Y X0 X1 X2 a0 a1 a2 t0 t1 t2 ψ0 ψ1 ψ2 Ys Y' G α Lip Gg S1 T1 KR F ag) :
    G ≤ Gg := by have := h.α0; linarith [h.hGg]

/-- A pairing with a summable first argument is summable. -/
theorem DetHyp.summ_first (h : DetHyp R Y X0 X1 X2 a0 a1 a2 t0 t1 t2 ψ0 ψ1 ψ2 Ys Y' G α Lip Gg S1 T1 KR F ag)
    {Z0 Z1 Z2 : Lie N} (h0 : ‖Z0‖ ≤ 1) (h1 : ‖Z1‖ ≤ 1) (h2 : ‖Z2‖ ≤ 1) {a b c : Link ℤ → ℝ}
    {S : ℝ≥0∞} (hS : S ≠ ⊤) (ha : ∑' f, ENNReal.ofReal |a f| ≤ S) {B C' : ℝ}
    (hb : ∀ g, |b g| ≤ B) (hc : ∀ g, |c g| ≤ C') : Summable (tripS R Y Z0 Z1 Z2 a b c) :=
  summable_tripS R Y h0 h1 h2 (S := S) (W1 := ENNReal.ofReal B) (W2 := ENNReal.ofReal C')
    (KR := KR) (ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top hS ENNReal.ofReal_ne_top)
      ENNReal.ofReal_ne_top) h.KRfin) ha (fun g => ENNReal.ofReal_le_ofReal (hb g))
    (fun g => ENNReal.ofReal_le_ofReal (hc g)) h.rowKR

/-- A pairing whose second argument is `a₁` is summable. -/
theorem DetHyp.summ_a1 (h : DetHyp R Y X0 X1 X2 a0 a1 a2 t0 t1 t2 ψ0 ψ1 ψ2 Ys Y' G α Lip Gg S1 T1 KR F ag)
    {c : Link ℤ → ℝ} {C' : ℝ} (hc : ∀ g, |c g| ≤ C') : Summable (tripS R Y X0 X1 X2 c a1 a2) :=
  summable_tripS_swap01 R Y (h.summ_first h.hX1 h.hX0 h.hX2 h.S1fin h.sumS1 hc h.a2le)

/-- **Step 4** at a link `f ∈ Y` (10:324-334). -/
theorem DetHyp.step4 (h : DetHyp R Y X0 X1 X2 a0 a1 a2 t0 t1 t2 ψ0 ψ1 ψ2 Ys Y' G α Lip Gg S1 T1 KR F ag)
    {f : Link ℤ} (hf : f ∈ Ys) :
    ‖trip R Y X0 X1 X2 (Pi.single f 1) a1 a2‖ₑ ≤ ag + (ag +
      (ENNReal.ofReal (Lip ^ 2 * (Real.log β ^ 4) ^ 2) * wlRowNorm R 2 Y f 0 +
        ENNReal.ofReal (Lip ^ 2) * F)) := by
  have hα := h.α0
  have hS : ∑' g, ENNReal.ofReal |(Pi.single f 1 : Link ℤ → ℝ) g| ≤ 1 := by
    simpa using tsum_single_le f 1
  set u1 : Link ℤ → ℝ := fun g => t1 g - t1 (f.1, g.2)
  set u2 : Link ℤ → ℝ := fun g => t2 g - t2 (f.1, g.2)
  set φ1 : Pt ℤ → ℝ := ψ1 + fun y => ∑ k, (y k : ℝ) * t1 (f.1, k)
  set φ2 : Pt ℤ → ℝ := ψ2 + fun y => ∑ k, (y k : ℝ) * t2 (f.1, k)
  have hd1 : ∀ g, a1 g = grad φ1 g + u1 g := fun g => by
    rw [grad_add_real, grad_affine, h.dec1]; simp only [u1]; ring
  have hd2 : ∀ g, a2 g = grad φ2 g + u2 g := fun g => by
    rw [grad_add_real, grad_affine, h.dec2]; simp only [u2]; ring
  have hu1 : ∀ g, |u1 g| ≤ 2 * α := fun g =>
    (abs_sub _ _).trans (by linarith [h.t1le g, h.t1le (f.1, g.2)])
  have hu2 : ∀ g, |u2 g| ≤ 2 * α := fun g =>
    (abs_sub _ _).trans (by linarith [h.t2le g, h.t2le (f.1, g.2)])
  have hg1 : ∀ g, |grad φ1 g| ≤ Gg := fun g => by
    have : grad φ1 g = a1 g - u1 g := by rw [hd1 g]; ring
    rw [this]; exact (abs_sub _ _).trans (by linarith [h.a1le g, hu1 g, h.hGg])
  have hg2 : ∀ g, |grad φ2 g| ≤ Gg := fun g => by
    have : grad φ2 g = a2 g - u2 g := by rw [hd2 g]; ring
    rw [this]; exact (abs_sub _ _).trans (by linarith [h.a2le g, hu2 g, h.hGg])
  have hl1 : ∀ g, |u1 g| ≤ Lip * ldist f g := fun g => h.lip1 f.1 g.1 g.2
  have hl2 : ∀ g, |u2 g| ≤ Lip * ldist f g := fun g => h.lip2 f.1 g.1 g.2
  have sm := fun {b c : Link ℤ → ℝ} {B C' : ℝ} (hb : ∀ g, |b g| ≤ B) (hc : ∀ g, |c g| ≤ C') =>
    h.summ_first h.hX0 h.hX1 h.hX2 (a := Pi.single f 1) ENNReal.one_ne_top hS hb hc
  rw [trip_add_mid R Y hd1 (sm hg1 h.a2le) (sm hu1 h.a2le),
    trip_add_right R Y hd2 (sm hu1 hg2) (sm hu1 hu2)]
  refine (enorm_add_le _ _).trans (add_le_add ?_ ((enorm_add_le _ _).trans (add_le_add ?_ ?_)))
  · rw [trip_swap12, trip_single, one_mul]
    exact h.gauge f hf X0 X2 X1 h.hX0 h.hX2 h.hX1 a2 φ1 (fun g => (h.a2le g).trans h.G_le) hg1
  · rw [trip_single, one_mul]
    exact h.gauge f hf X0 X1 X2 h.hX0 h.hX1 h.hX2 u1 φ2 (fun g => (hu1 g).trans (by linarith [h.hGg,
      h.G0])) hg2
  · rw [trip_single, one_mul]
    exact inner_main_le R Y h.hX0 h.hX1 h.hX2 h.bas h.Lip0 f hl1 hl2 (h.rowF f)

/-- **Step 3**, the gradient part of the first argument (10:316-320). -/
theorem DetHyp.step3 (h : DetHyp R Y X0 X1 X2 a0 a1 a2 t0 t1 t2 ψ0 ψ1 ψ2 Ys Y' G α Lip Gg S1 T1 KR F ag) :
    ‖trip R Y X0 X1 X2 (grad ψ0) a1 a2‖ₑ ≤
      S1 * ag + T1 * (ENNReal.ofReal G * ENNReal.ofReal Gg * KR) := by
  have hg0 : ∀ g, |grad ψ0 g| ≤ Gg := fun g => by
    have : grad ψ0 g = a0 g - t0 g := by rw [h.dec0 g]; ring
    rw [this]; exact (abs_sub _ _).trans (by linarith [h.a0le g, h.t0le g, h.hGg, h.α0])
  rw [trip_swap01, trip_swap12, trip_sum_left R Y
    (h.summ_first h.hX1 h.hX2 h.hX0 h.S1fin h.sumS1 h.a2le hg0)]
  refine enorm_tsum_le_tsum_enorm.trans ((tsum_congr fun f => by
    rw [enorm_mul, Real.enorm_eq_ofReal_abs]).trans_le ?_)
  refine sum_split_le h.sumS1 h.sumT1 (fun f hf => ?_) (fun f => ?_)
  · exact h.gauge f (h.sub f hf) X1 X2 X0 h.hX1 h.hX2 h.hX0 a2 ψ0 (fun g => (h.a2le g).trans h.G_le)
      hg0
  · exact inner_le_KR R Y h.hX1 h.hX2 h.hX0 h.a2le hg0 f (h.rowKR f)

/-- The first argument restricted to the complement of `Y` (10:322). -/
theorem DetHyp.stepOut (h : DetHyp R Y X0 X1 X2 a0 a1 a2 t0 t1 t2 ψ0 ψ1 ψ2 Ys Y' G α Lip Gg S1 T1 KR F ag) :
    ‖trip R Y X0 X1 X2 (fun g => if g ∈ Ys then 0 else t0 g) a1 a2‖ₑ ≤
      S1 * (ENNReal.ofReal G * ENNReal.ofReal α * F) +
        T1 * (ENNReal.ofReal G * ENNReal.ofReal α * KR) := by
  have hc : ∀ g, |(fun g => if g ∈ Ys then 0 else t0 g) g| ≤ α := fun g => by
    by_cases hg : g ∈ Ys
    · simp [hg, h.α0]
    · simpa [hg] using h.t0le g
  rw [trip_swap01, trip_swap12, trip_sum_left R Y
    (h.summ_first h.hX1 h.hX2 h.hX0 h.S1fin h.sumS1 h.a2le hc)]
  refine enorm_tsum_le_tsum_enorm.trans ((tsum_congr fun f => by
    rw [enorm_mul, Real.enorm_eq_ofReal_abs]).trans_le ?_)
  refine sum_split_le h.sumS1 h.sumT1 (fun f hf => ?_) (fun f => ?_)
  · refine inner_far_le R Y h.hX1 h.hX2 h.hX0 h.a2le hc f (fun g hg => ?_) (h.rowF f)
    refine h.sep f hf g fun hgY => hg ?_
    simp [hgY]
  · exact inner_le_KR R Y h.hX1 h.hX2 h.hX0 h.a2le hc f (h.rowKR f)

/-- The first argument restricted to `Y`: a finite sum over the links of `Y`. -/
theorem DetHyp.stepIn (h : DetHyp R Y X0 X1 X2 a0 a1 a2 t0 t1 t2 ψ0 ψ1 ψ2 Ys Y' G α Lip Gg S1 T1 KR F ag) :
    ‖trip R Y X0 X1 X2 (fun g => if g ∈ Ys then t0 g else 0) a1 a2‖ₑ ≤
      ∑ f ∈ Ys, ENNReal.ofReal α * ‖trip R Y X0 X1 X2 (Pi.single f 1) a1 a2‖ₑ := by
  set c : Link ℤ → ℝ := fun g => if g ∈ Ys then t0 g else 0
  have hc0 : ∀ g, g ∉ Ys → c g = 0 := fun g hg => by simp [c, hg]
  have hcS : ∑' g, ENNReal.ofReal |c g| ≤ ∑ g ∈ Ys, ENNReal.ofReal |c g| :=
    (tsum_eq_sum fun g hg => by rw [hc0 g hg]; simp).le
  have hsum : Summable (tripS R Y X0 X1 X2 c a1 a2) :=
    h.summ_first h.hX0 h.hX1 h.hX2 (ENNReal.sum_ne_top.2 fun _ _ => ENNReal.ofReal_ne_top) hcS
      h.a1le h.a2le
  rw [trip_sum_left R Y hsum, tsum_eq_sum (s := Ys) fun g hg => by rw [hc0 g hg, zero_mul]]
  refine (enorm_sum_le _ _).trans (Finset.sum_le_sum fun f hf => ?_)
  rw [enorm_mul, Real.enorm_eq_ofReal_abs]
  have e : c f = t0 f := by simp [c, hf]
  rw [e]
  gcongr
  · exact h.t0le f
  · rw [trip_single, one_mul]

/-- **Steps 3-4 for one sample.** -/
theorem DetHyp.det (h : DetHyp R Y X0 X1 X2 a0 a1 a2 t0 t1 t2 ψ0 ψ1 ψ2 Ys Y' G α Lip Gg S1 T1 KR F ag) :
    ‖trip R Y X0 X1 X2 a0 a1 a2‖ₑ ≤
      (S1 * ag + T1 * (ENNReal.ofReal G * ENNReal.ofReal Gg * KR)) +
        (S1 * (ENNReal.ofReal G * ENNReal.ofReal α * F) +
          T1 * (ENNReal.ofReal G * ENNReal.ofReal α * KR)) +
        ∑ f ∈ Ys, ENNReal.ofReal α * (ag + (ag +
          (ENNReal.ofReal (Lip ^ 2 * (Real.log β ^ 4) ^ 2) * wlRowNorm R 2 Y f 0 +
            ENNReal.ofReal (Lip ^ 2) * F))) := by
  have hg0 : ∀ g, |grad ψ0 g| ≤ Gg := fun g => by
    have : grad ψ0 g = a0 g - t0 g := by rw [h.dec0 g]; ring
    rw [this]; exact (abs_sub _ _).trans (by linarith [h.a0le g, h.t0le g, h.hGg, h.α0])
  set cI : Link ℤ → ℝ := fun g => if g ∈ Ys then t0 g else 0
  set cO : Link ℤ → ℝ := fun g => if g ∈ Ys then 0 else t0 g
  have hI : ∀ g, |cI g| ≤ α := fun g => by
    by_cases hg : g ∈ Ys
    · simpa [cI, hg] using h.t0le g
    · simp [cI, hg, h.α0]
  have hO : ∀ g, |cO g| ≤ α := fun g => by
    by_cases hg : g ∈ Ys
    · simp [cO, hg, h.α0]
    · simpa [cO, hg] using h.t0le g
  have hsplit : ∀ g, t0 g = cI g + cO g := fun g => by
    by_cases hg : g ∈ Ys <;> simp [cI, cO, hg]
  rw [trip_add_left R Y h.dec0 (h.summ_a1 hg0) (h.summ_a1 h.t0le),
    trip_add_left R Y hsplit (h.summ_a1 hI) (h.summ_a1 hO)]
  refine (enorm_add_le _ _).trans ?_
  rw [add_assoc]
  refine add_le_add h.step3 (((enorm_add_le _ _).trans (add_le_add ?_ h.stepOut)).trans_eq
    (add_comm _ _))
  exact h.stepIn.trans (Finset.sum_le_sum fun f hf => by gcongr; exact h.step4 hf)

end Steps

end YMFlow.M2.Proofs.Halving
