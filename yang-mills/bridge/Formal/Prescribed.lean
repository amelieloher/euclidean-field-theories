import YM.Shoot.Race

/-!
A descent from a *prescribed* top parameter in the Wilson construction.
The proof consumes a ready recipe. It does not choose the top parameter by
shooting at a bottom target. No new assumptions are made on a relay's output band.
-/

set_option autoImplicit false
noncomputable section

namespace YM.HS

open Filter Set Function Lattice RG RG.Shoot
open scoped Topology

variable {G : Gauge} (a : Levels G)

abbrev H (j : ℕ) := a.clock.hatBeta j

def charge : ℕ → ℝ
  | 0 => 0
  | j+1 => charge j + (a.params (j+1)).drift

lemma charge_nonneg (j : ℕ) : 0 ≤ charge a j := by
  induction j with
  | zero => exact le_rfl
  | succ j ih => rw [charge]; exact add_nonneg ih (a.params (j+1)).drift_ge

lemma step_pos (i : ℕ) : 0 < Real.log (a.S.block i).val := by
  apply Real.log_pos
  exact_mod_cast (show 1 < (a.S.block i).val by have := a.S.block_large i; omega)

lemma h_step (i : ℕ) :
    H a (i+1) = H a i + G.slopeConstant * Real.log (a.S.block i).val := by
  unfold H Calendar.hatBeta
  rw [Schedule.scale_succ, mul_add, add_assoc]

lemma h_mono (hG : G.Simple) : StrictMono (H a) := by
  apply strictMono_nat_of_lt_succ
  intro i
  rw [h_step]
  exact lt_add_of_pos_right _ (mul_pos (Gauge.slopeConstant_pos hG) (step_pos ..))

lemma h_top (hG : G.Simple) : Tendsto (H a) atTop atTop := by
  exact tendsto_atTop_add_const_left _ _
    (a.S.divergent.const_mul_atTop (Gauge.slopeConstant_pos hG))

lemma log_mono : Monotone fun i => Real.log (a.S.block i).val := by
  intro i j hij
  apply Real.log_le_log (by positivity)
  have he : (a.clock.factor (a.clock.J (i+1))).val ≤ (a.clock.factor (a.clock.J (j+1))).val :=
    a.fits.monotoneL (a.fits.mono (Nat.succ_le_succ hij))
  rw [a.fits.sameFactor, a.fits.sameFactor] at he
  exact_mod_cast he

lemma envelope {N i : ℕ} {u w β : ℝ} (_hi : i < N)
    (step : |w-u-G.slopeConstant*Real.log (a.S.block i).val| ≤ (a.params (i+1)).drift)
    (hw : |w-H a (i+1)| + charge a (i+1) ≤ |β-H a N| + charge a N) :
    |u-H a i| + charge a i ≤ |β-H a N| + charge a N := by
  rw [h_step, charge] at hw
  have e := abs_le.mp step
  have d := abs_le.mp (le_refl |w-(H a i+G.slopeConstant*Real.log (a.S.block i).val)|)
  rw [← le_sub_iff_add_le, abs_le]
  constructor <;> linarith

variable {a} {R : Recipe a}

lemma enters {N m i : ℕ} {β u : ℝ} (hG : G.Simple)
    (h : |β-H a N| + charge a N ≤ H a m/2) (hi : m ≤ i)
    (hu : |u-H a i| + charge a i ≤ |β-H a N| + charge a N) :
    u ∈ band a i := by
  have e := (h_mono a hG).monotone hi
  have f := charge_nonneg a i
  have d := abs_le.mp (le_refl |u-H a i|)
  change H a i/2 ≤ u ∧ u ≤ 2*H a i
  constructor <;> linarith [abs_nonneg (u-H a i)]

/-- A literal trajectory on the native dependent configuration types. -/
theorem descend (hG : G.Simple) (ready : ∀ N p, R.Issues N p)
    {N m : ℕ} (p : ℕ) {β : ℝ} (hm : m ≤ N)
    (safe : |β-H a N| + charge a N ≤ H a m / 2) :
    ∃ T : Trail a p, Competes R p N m T ∧ (T N).beta = β ∧
      ∀ i, m ≤ i → i ≤ N → |(T i).beta-H a i| + charge a i ≤
        |β-H a N| + charge a N := by
  classical
  have hs : β ∈ band a N := enters hG safe hm le_rfl
  have cut : Icc β β ⊆ band a N := by simpa using hs
  obtain ⟨Q,hQ,hinit⟩ := (ready N p).initial
  let pad : Trail a p := fun i => (ready i p).initial.choose β
  have build (k : ℕ) (hk : k ≤ N) (hmk : m ≤ k) :
      ∃ T : ℝ → Trail a p, Curve (a.budget k) (fun x => T x k) (Icc β β) ∧
        ∀ x ∈ Icc β β, Competes R p N k (T x) ∧ (T x N).beta = β ∧
          ∀ i, k ≤ i → i ≤ N → |(T x i).beta-H a i| + charge a i ≤
            |β-H a N| + charge a N := by
    induction hk using Nat.decreasingInduction with
    | self =>
      let T := fun x => update pad N (Q x)
      have hT (x) : T x N = Q x := update_self ..
      refine ⟨T, ?_, ?_⟩
      · simp only [hT]; exact hQ.mono cut
      intro x hx
      obtain rfl : x = β := le_antisymm hx.2 hx.1
      obtain ⟨e,hl,hst⟩ := hinit _ hs
      have eb : (T x N).beta = x := by rw [hT, e]
      refine ⟨⟨?_, by rw [hT]; exact hst, ?_⟩, eb, ?_⟩
      · intro i hi hj
        rw [Nat.le_antisymm hj hi, hT]
        exact ⟨hl, by rw [e]; exact hs⟩
      · intro i hi hj
        omega
      intro i hi hj
      rw [Nat.le_antisymm hj hi, eb]
    | of_succ i hi ih =>
      obtain ⟨F,hF,hpath⟩ := ih (by omega)
      obtain ⟨T,hT,hrel⟩ := (ready N p).advances i hi β β le_rfl
        (fun x => F x (i+1)) hF (fun x hx => (hpath x hx).1.prices _ le_rfl hi)
      let Y := fun x => update (F x) i (T x)
      have head (x) : Y x i = T x := update_self ..
      have tail (x) (j : ℕ) (hj : i < j) : Y x j = F x j :=
        update_of_ne (Nat.ne_of_gt hj) ..
      refine ⟨Y, ?_, ?_⟩
      · simp only [head]; exact hT
      intro x hx
      obtain ⟨hl,hr⟩ := hrel x hx
      obtain ⟨hC,he,hb⟩ := hpath x hx
      have next := envelope a hi hr.drift (hb _ le_rfl hi)
      refine ⟨⟨?_, by rw [tail x N hi]; exact hC.fromTop, ?_⟩, ?_, ?_⟩
      · intro j hij hj
        rcases eq_or_lt_of_le hij with rfl|hij
        · rw [head]
          exact ⟨hl, enters hG safe hmk next⟩
        rw [tail x j hij]
        exact hC.prices _ hij hj
      · intro j hij hj
        rcases eq_or_lt_of_le hij with rfl|hij
        · rw [head, tail x _ (Nat.lt_succ_self _)]
          exact hr
        rw [tail x j hij, tail x (j+1) (by omega)]
        exact hC.persists _ hij hj
      · rw [tail x N hi, he]
      intro j hij hj
      rcases eq_or_lt_of_le hij with rfl|hij
      · rw [head]; exact next
      rw [tail x j hij]
      exact hb _ hij hj
  obtain ⟨T,_,ht⟩ := build m hm le_rfl
  exact ⟨T β, ht β (left_mem_Icc.mpr le_rfl)⟩

variable (a)

def allowance (N : ℕ) := 1 + (H a (N+1)-H a N) + charge a N

def target (N : ℕ) := Real.sqrt (allowance a N * H a N)

lemma charge_small (hG : G.Simple) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ i in atTop, charge a i ≤ r * H a i := by
  have hc := Gauge.slopeConstant_pos hG
  have hq : 0 < r * G.slopeConstant / 2 := half_pos (mul_pos hr hc)
  have hz : Tendsto (fun m => ((a.clock.J (m+1):ℝ)^2)⁻¹) atTop (𝓝 0) := by
    have hu := a.fits.deep.comp (tendsto_add_atTop_nat 1)
    exact tendsto_inv_atTop_zero.comp
      ((tendsto_pow_atTop (n:=2) (by decide)).comp (tendsto_natCast_atTop_atTop.comp hu))
  obtain ⟨j,hj⟩ := eventually_atTop.mp (hz.eventually (ge_mem_nhds hq))
  have tail (i : ℕ) (hi : j ≤ i) :
      charge a i ≤ charge a j + (r * G.slopeConstant / 2) * (a.S.scale i - a.S.scale j) := by
    induction i, hi using Nat.le_induction with
    | base => simp
    | succ i hi ih =>
      have hd := (div_le_iff₀ (step_pos a i)).mp ((a.fits.driftSmall i).trans (hj i hi))
      rw [charge, Schedule.scale_succ]
      linarith
  filter_upwards [eventually_ge_atTop j,
    (a.S.divergent.const_mul_atTop hq).eventually_ge_atTop (charge a j)] with i hi hb
  change charge a j ≤ r * G.slopeConstant / 2 * a.S.scale i at hb
  change charge a i ≤ r * (a.clock.bar + G.slopeConstant * a.S.scale i)
  linarith [tail i hi, mul_nonneg hq.le (scale_nn a j), mul_pos hr a.clock.bar_pos]

lemma allowance_small (hG : G.Simple) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ i in atTop, allowance a i ≤ r * H a i := by
  have hq : 0 < r / 3 := by positivity
  have hm : Tendsto (fun i => Real.log (a.S.block i).val / a.S.scale i) atTop (𝓝 0) :=
    a.fits.mesh
  filter_upwards [charge_small a hG hq,
    (h_top a hG).eventually_ge_atTop (1/(r/3)),
    hm.eventually (ge_mem_nhds hq), a.S.divergent.eventually_gt_atTop 0] with i hE h1 he hs
  have e := (div_le_iff₀ hq).mp h1
  have hL : Real.log (a.S.block i).val / a.S.scale i ≤ r / 3 := he
  have d := mul_le_mul_of_nonneg_left ((div_le_iff₀ hs).mp hL)
    (Gauge.slopeConstant_pos hG).le
  unfold allowance
  rw [h_step]
  unfold H Calendar.hatBeta at *
  linarith [mul_pos hq a.clock.bar_pos]

lemma first_ge (hG : G.Simple) {N : ℕ} {w : ℝ} (hs : H a 0 < w) (hf : w ≤ H a N) :
    ∃ k, k ≤ N ∧ (∀ j, j < k → H a j < w) ∧ w ≤ H a k ∧
      H a k ≤ w + (H a (N+1)-H a N) := by
  classical
  have ht : ∃ k, w ≤ H a k := ⟨N,hf⟩
  let k := Nat.find ht
  have hkn : k ≤ N := Nat.find_min' ht hf
  have hmin (j) (hj : j < k) : H a j < w := not_le.mp (Nat.find_min ht hj)
  have hw : w ≤ H a k := Nat.find_spec ht
  refine ⟨k,hkn,hmin,hw,?_⟩
  have hkp : 0 < k := Nat.pos_of_ne_zero (fun e => by rw [e] at hw; linarith)
  have hprev := hmin (k-1) (by omega)
  have hg := mul_le_mul_of_nonneg_left
    (log_mono a (show k-1 ≤ N by omega)) (Gauge.slopeConstant_pos hG).le
  have hp := h_step a (k-1)
  rw [Nat.sub_add_cancel hkp] at hp
  rw [h_step a N]
  linarith

lemma target_sq (hG : G.Simple) (N : ℕ) :
    target a N ^ 2 = allowance a N * H a N := by
  have hd := sub_nonneg.mpr ((h_mono a hG).monotone (Nat.le_succ N))
  have ht : 0 < H a N := lt_trans zero_lt_one (a.fits.delayed N)
  have hf := charge_nonneg a N
  refine Real.sq_sqrt ?_
  unfold allowance
  positivity

variable {a}

/-- The running scale is selected before the volume or the top parameter in this cell.
The right endpoint of each cell belongs to the next cell. -/
def Window (R : Recipe a) (ε β : ℝ) (j₀ N k : ℕ) : Prop :=
  H a N ≤ β ∧ β < H a (N+1) ∧ j₀ < k ∧ k ≤ N ∧
  (∀ j, j < k → H a j < target a N) ∧ target a N ≤ H a k ∧
  H a k ≤ target a N + (H a (N+1)-H a N) ∧ H a k ≤ ε * H a N ∧
  |G.slopeConstant * (a.S.scale N - a.S.scale k) - β| ≤ ε * β ∧
    ∀ p, ∃ T : Trail a p, Competes R p N k T ∧ (T N).beta = β ∧
      ∀ i, k ≤ i → i ≤ N → |(T i).beta - H a i| ≤ ε * H a i ∧
        |(T i).beta - H a i| + charge a i ≤ |β-H a N| + charge a N

lemma cells (hG : G.Simple) (ready : ∀ N p, R.Issues N p)
    {ε : ℝ} (he : 0 < ε) (j₀ : ℕ) :
    ∀ᶠ N in atTop, ∃ k, ∀ β, H a N ≤ β → β < H a (N+1) → Window R ε β j₀ N k := by
  let r := min (ε/4) (1/4)
  have hr : 0 < r := by unfold r; positivity
  have hrq : r ≤ 1/4 := min_le_right _ _
  have hre : r ≤ ε/4 := min_le_left _ _
  filter_upwards [allowance_small a hG (pow_pos hr 2),
    (h_top a hG).eventually_gt_atTop (H a j₀ ^ 2)] with N hB hN
  have hH : 0 < H a N := lt_trans zero_lt_one (a.fits.delayed N)
  have hd := sub_nonneg.mpr ((h_mono a hG).monotone (Nat.le_succ N))
  have hF := charge_nonneg a N
  have hB1 : 1 ≤ allowance a N := by unfold allowance; linarith
  have hW : 0 ≤ target a N := Real.sqrt_nonneg _
  have hS := target_sq a hG N
  have hj : H a j₀ < target a N := by
    nlinarith [mul_le_mul_of_nonneg_right hB1 hH.le]
  have hw : target a N ≤ r * H a N := by
    nlinarith [mul_le_mul_of_nonneg_right hB hH.le, mul_pos hr hH]
  have hb : allowance a N ≤ r * target a N := by
    apply le_of_mul_le_mul_right _ hH
    rw [← hS]
    nlinarith [mul_le_mul_of_nonneg_left hw hW]
  have hg : H a (N+1) - H a N ≤ allowance a N := by unfold allowance; linarith
  have hw' : target a N ≤ H a N := by
    nlinarith [mul_le_mul_of_nonneg_right hrq hH.le]
  have hs := ((h_mono a hG).monotone (Nat.zero_le j₀)).trans_lt hj
  obtain ⟨k,hkn,hmin,hk,hmax⟩ := first_ge a hG hs hw'
  have hjk : j₀ < k := (h_mono a hG).lt_iff_lt.mp (hj.trans_le hk)
  have hkr : H a k ≤ (2*r) * H a N := by
    linarith [mul_le_mul_of_nonneg_left hw' hr.le]
  refine ⟨k,?_⟩
  intro β hl hu
  have hβ : |β-H a N| + charge a N ≤ allowance a N := by
    rw [abs_of_nonneg (sub_nonneg.mpr hl)]
    unfold allowance
    linarith
  have safe : |β-H a N| + charge a N ≤ H a k / 2 := by
    linarith [mul_le_mul_of_nonneg_right hrq hW]
  have hex := mul_le_mul_of_nonneg_right hre hH.le
  refine ⟨hl,hu,hjk,hkn,hmin,hk,hmax,?_,?_,?_⟩
  · linarith [mul_pos he hH]
  · have eq : G.slopeConstant * (a.S.scale N - a.S.scale k) = H a N - H a k := by
      unfold H Calendar.hatBeta
      ring
    rw [eq, abs_of_nonpos (by linarith)]
    linarith [mul_le_mul_of_nonneg_left hl he.le,
      mul_le_mul_of_nonneg_left hw' hr.le, mul_pos he hH]
  intro p
  obtain ⟨T,hT,ht,hb'⟩ := descend hG ready p hkn safe
  refine ⟨T,hT,ht,?_⟩
  intro i hi hin
  have hiw := hk.trans ((h_mono a hG).monotone hi)
  have hif := charge_nonneg a i
  exact ⟨by linarith [hb' i hi hin,
    mul_le_mul_of_nonneg_right (show r ≤ ε by linarith) hW,
    mul_le_mul_of_nonneg_left hiw he.le], hb' i hi hin⟩

/-- All sufficiently large real Wilson parameters. The log length is asymptotic
to the prescribed parameter divided by the one-loop slope. -/
theorem prescribed (hG : G.Simple) (ready : ∀ N p, R.Issues N p)
    {ε : ℝ} (he : 0 < ε) (j₀ : ℕ) :
    ∀ᶠ β : ℝ in atTop, ∃ N k, Window R ε β j₀ N k := by
  classical
  obtain ⟨N₀,h₀⟩ := eventually_atTop.mp (cells hG ready he j₀)
  filter_upwards [eventually_ge_atTop (H a N₀)] with β hβ
  have hex : ∃ j, β < H a j := ((h_top a hG).eventually_gt_atTop β).exists
  let j := Nat.find hex
  have hh : β < H a j := Nat.find_spec hex
  have hj : N₀ < j := (h_mono a hG).lt_iff_lt.mp (hβ.trans_lt hh)
  have hl : H a (j-1) ≤ β := not_lt.mp (Nat.find_min hex (show j-1 < j by omega))
  obtain ⟨k,hk⟩ := h₀ (j-1) (by omega)
  exact ⟨j-1,k,hk β hl (by rwa [Nat.sub_add_cancel (by omega)])⟩

def g (z : ℝ) := (Real.sqrt z)⁻¹

lemma cubic_id {z w d : ℝ} (hz : 0 < z) (hw : 0 < w) (hd : 0 < d) :
    (w-z)/d / (Real.sqrt (z/w) * (1+Real.sqrt (z/w))) =
    (g z - g w)/(d*g w^3) := by
  unfold g
  rw [Real.sqrt_div hz.le]
  have h₁ := Real.sqrt_pos.mpr hz
  have h₂ := Real.sqrt_pos.mpr hw
  have he : w-z = (Real.sqrt w-Real.sqrt z)*(Real.sqrt w+Real.sqrt z) := by
    nlinarith [Real.sq_sqrt hw.le,Real.sq_sqrt hz.le]
  rw [he]
  field_simp

abbrev width (a : Levels G) (j : ℕ) := Real.log (a.S.block j).val

lemma width_lower (a : Levels G) (j : ℕ) :
    Real.log 2 ≤ width a j := by
  apply Real.log_le_log (by norm_num)
  exact_mod_cast (show 2 ≤ (a.S.block j).val by have := a.S.block_large j; omega)

variable {α : Type*} {l : Filter α} {i : α → ℕ}

lemma div_width {e : α → ℝ} (a : Levels G) (i : α → ℕ)
    (he : Tendsto e l (𝓝 0)) : Tendsto (fun x => e x / width a (i x)) l (𝓝 0) := by
  have hc : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [tendsto_zero_iff_abs_tendsto_zero]
  have h : Tendsto (fun x => |e x| / Real.log 2) l (𝓝 0) := by
    simpa using he.abs.div_const (Real.log 2)
  apply squeeze_zero' (Eventually.of_forall (fun _ => abs_nonneg _)) _ h
  refine Eventually.of_forall (fun x => ?_)
  rw [abs_div, abs_of_pos (step_pos a _)]
  exact div_le_div_of_nonneg_left (abs_nonneg _) hc (width_lower ..)

lemma small_step (hG : G.Simple) (hi : Tendsto i l atTop) {w : α → ℝ}
    (hw : ∀ᶠ x in l, H a (i x)/4 ≤ w x) :
    Tendsto (fun x => width a (i x) / w x) l (𝓝 0) := by
  have hc := Gauge.slopeConstant_pos hG
  have ht := a.S.divergent.comp hi
  have hm : Tendsto (fun x => width a (i x) / a.S.scale (i x)) l (𝓝 0) :=
    a.fits.mesh.comp hi
  have hb : Tendsto (fun x => 4 / G.slopeConstant * (width a (i x) / a.S.scale (i x)))
      l (𝓝 0) := by simpa using hm.const_mul (4 / G.slopeConstant)
  have he : ∀ᶠ x in l, G.slopeConstant * a.S.scale (i x) / 4 ≤ w x := by
    filter_upwards [hw] with x h
    change (a.clock.bar + G.slopeConstant * a.S.scale (i x)) / 4 ≤ w x at h
    linarith [a.clock.bar_pos]
  apply squeeze_zero' _ _ hb
  · filter_upwards [he, ht.eventually_gt_atTop 0] with x h hs
    have hs' : 0 < a.S.scale (i x) := hs
    exact div_nonneg (step_pos ..).le ((show 0 < G.slopeConstant * a.S.scale (i x) / 4
        by positivity).le.trans h)
  filter_upwards [he, ht.eventually_gt_atTop 0] with x h hs
  have hs' : 0 < a.S.scale (i x) := hs
  apply (div_le_div_of_nonneg_left (step_pos ..).le (by positivity) h).trans
  exact le_of_eq (by ring)

/-- No tuning or volume restriction on the net. The two measured stiffnesses
can have arbitrary absolute errors tending to zero. -/
theorem one_loop (hG : G.Simple) (hi : Tendsto i l atTop)
    {N p k : α → ℕ} (T : ∀ x, Trail a (p x))
    (hT : ∀ x, Competes R (p x) (N x) (k x) (T x))
    (hk : ∀ x, k x ≤ i x) (hn : ∀ x, i x < N x)
    {z w : α → ℝ}
    (hz : Tendsto (fun x => z x - (T x (i x)).beta) l (𝓝 0))
    (hw : Tendsto (fun x => w x - (T x (i x+1)).beta) l (𝓝 0)) :
    (∀ᶠ x in l, 0 < z x ∧ z x < w x) ∧
    Tendsto (fun x => (w x-z x)/width a (i x)) l (𝓝 G.slopeConstant) ∧
    Tendsto (fun x => (g (z x)-g (w x))/(width a (i x)*g (w x)^3))
      l (𝓝 (G.slopeConstant/2)) := by
  let c := G.slopeConstant
  let d := fun x => width a (i x)
  let t := fun x => (T x (i x+1)).beta
  let b := fun x => (T x (i x)).beta
  have hc : 0 < c := Gauge.slopeConstant_pos hG
  have hd (x) : 0 < d x := step_pos a (i x)
  have he : Tendsto (fun x => ((a.clock.J (i x+1):ℝ)^2)⁻¹) l (𝓝 0) := by
    have hu := a.fits.deep.comp ((tendsto_add_atTop_nat 1).comp hi)
    exact tendsto_inv_atTop_zero.comp
      ((tendsto_pow_atTop (n:=2) (by decide)).comp (tendsto_natCast_atTop_atTop.comp hu))
  have hr : Tendsto (fun x => (t x-b x-c*d x) / d x) l (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    apply squeeze_zero' (Eventually.of_forall (fun _ => abs_nonneg _)) _ he
    refine Eventually.of_forall (fun x => ?_)
    rw [abs_div,abs_of_pos (hd x)]
    exact (div_le_div_of_nonneg_right ((hT x).persists _ (hk x) (hn x)).drift
      (hd x).le).trans (a.fits.driftSmall (i x))
  have hs : Tendsto (fun x => (w x-z x) / d x) l (𝓝 c) := by
    have hy := ((hr.add (div_width a i hw)).sub (div_width a i hz)).add
      (tendsto_const_nhds (x:=c))
    rw [zero_add, sub_zero,zero_add] at hy
    refine hy.congr' (Eventually.of_forall (fun x => ?_))
    change (t x-b x-c*d x)/d x + (w x-t x)/d x - (z x-b x)/d x + c = _
    have := hd x
    field_simp
    ring
  have hp : ∀ᶠ x in l, 0 < z x ∧ z x < w x ∧ H a (i x)/4 ≤ w x := by
    filter_upwards [hs.eventually_const_lt hc, (h_top a hG |>.comp hi).eventually_gt_atTop 4,
      hz.eventually_const_lt (show (-1:ℝ) < 0 by norm_num)] with x hsx hHx hzx
    have hh : 4 < H a (i x) := hHx
    have hl : H a (i x)/2 ≤ (T x (i x)).beta :=
      ((hT x).prices _ (hk x) (hn x).le).2.1
    have hu := (lt_div_iff₀ (hd x)).mp hsx
    exact ⟨by linarith, by linarith, by linarith⟩
  refine ⟨hp.mono (fun _ h => ⟨h.1,h.2.1⟩),hs,?_⟩
  have hq := small_step hG hi (w:=w) (a:=a) (hp.mono (fun _ h => h.2.2))
  have hrw : Tendsto (fun x => z x / w x) l (𝓝 1) := by
    have hy := (tendsto_const_nhds (x:=(1:ℝ))).sub (hs.mul hq)
    rw [mul_zero,sub_zero] at hy
    apply hy.congr'
    filter_upwards [hp] with x h
    have h₁ := hd x
    have h₂ := h.1.trans h.2.1
    change 1 - (w x-z x)/d x*(d x/w x) = _
    field_simp
    ring
  have hroot := hrw.sqrt
  rw [Real.sqrt_one] at hroot
  have hden := hroot.mul ((tendsto_const_nhds (x:=(1:ℝ))).add hroot)
  have hfin := hs.div hden (by norm_num)
  norm_num only [one_mul, one_add_one_eq_two] at hfin
  apply hfin.congr'
  filter_upwards [hp] with x h
  exact cubic_id h.1 (h.1.trans h.2.1) (hd x)

end YM.HS

#print axioms YM.HS.prescribed
#print axioms YM.HS.one_loop
