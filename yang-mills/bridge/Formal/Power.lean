import Fraction
import Step

/-!
Derive the summable budget from the local estimates in the fixed-factor
argument. The three analytic hypotheses in LocalBounds are for arbitrary
segments already admitted by the Wilson recipe. The top and measured fields
are estimates *before* changing to the integrated coordinate.
-/
set_option autoImplicit false
noncomputable section

namespace YM.HS

open Filter Lattice RG RG.Supply RG.Shoot Fixed
open scoped Topology

namespace Fixed

def coeff (q d A : ℝ) : ℝ :=
  A + |q| * (16*(2*d)^2+16*|q*d|+4*A)

def tail (q d A : ℝ) : ℝ :=
  (A+4*|q| * A) + 2*coeff q d A/d

def bound (q d A W : ℝ) : ℝ :=
  1 + d + |q| + A + |W| + tail q d A

variable {x y H q d A B W C : ℝ}

lemma coeff_nn (ha : 0 ≤ A) : 0 ≤ coeff q d A := by
  unfold coeff
  positivity

lemma tail_nn (hd : 0 < d) (ha : 0 ≤ A) : 0 ≤ tail q d A := by
  have := coeff_nn (q:=q) (d:=d) ha
  unfold tail
  positivity

lemma multiples (hd : 0 < d) (ha : 0 ≤ A) :
    1 ≤ bound q d A W ∧ d ≤ bound q d A W ∧ |q| ≤ bound q d A W ∧
    A ≤ bound q d A W ∧ |W| ≤ bound q d A W ∧ tail q d A ≤ bound q d A W := by
  have ht := tail_nn (q:=q) hd ha
  unfold bound
  constructor
  · linarith [abs_nonneg W, abs_nonneg q]
  repeat' apply And.intro <;> try linarith [abs_nonneg W, abs_nonneg q]

/-- Integrating the equation at the bare endpoint costs one inverse power. -/
lemma bare (hh : 1 ≤ H) (hd : 0 < d) (ha : 0 ≤ A)
    (hx : H/4 ≤ x) (hy : H/4 ≤ y)
    (close : |x-y| ≤ A) (top : |x-y-W| ≤ A/H) :
    |D q x-D q y-W| ≤ tail q d A/H := by
  have hp : 0 < H := by linarith
  have xp : 0 < x := by linarith
  have yp : 0 < y := by linarith
  have u : Real.log x - Real.log y ≤ 4*A/H := by
    apply (log_bound xp yp).trans
    rw [div_le_div_iff₀ yp hp]
    nlinarith [mul_le_mul_of_nonneg_right (abs_le.mp close).2 hp.le]
  have l : Real.log y - Real.log x ≤ 4*A/H := by
    apply (log_bound yp xp).trans
    rw [div_le_div_iff₀ xp hp]
    nlinarith [mul_le_mul_of_nonneg_right (abs_le.mp close).1 hp.le]
  have b : |q*(Real.log x-Real.log y)| ≤ |q| * (4*A/H) := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith,u⟩) (abs_nonneg _)
  have ex : 0 ≤ 2*coeff q d A/d := by
    have := coeff_nn (q:=q) (d:=d) ha
    positivity
  unfold D
  rw [show x+q*Real.log x-(y+q*Real.log y)-W =
       (x-y-W)+q*(Real.log x-Real.log y) by ring]
  refine ((abs_add_le ..).trans (add_le_add top b)).trans ?_
  rw [← mul_div_assoc, ← add_div, ← mul_assoc, mul_comm |q| 4]
  exact div_le_div_of_nonneg_right (le_add_of_nonneg_right ex) hp.le

/-- A single reciprocal controls the whole sum including the initial error. -/
lemma telescope (hh : 1 ≤ H) (hb : d ≤ H) (hd : 0 < d) (ha : 0 ≤ A) :
    loss q d H (A/H^2) + tail q d A/(H+d) ≤ tail q d A/H := by
  have hp : 0 < H := by linarith
  have cn := coeff_nn (q:=q) (d:=d) ha
  have h : loss q d H (A/H^2) ≤ coeff q d A/H^2 := by
    unfold loss coeff
    rw [add_div A, mul_div_assoc |q|]
    refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _))
    rw [add_assoc (16*(2*d)^2), add_div (16*(2*d)^2)]
    refine add_le_add le_rfl ?_
    have e : A/H^2 ≤ A/H := div_le_div_of_nonneg_left ha hp (by nlinarith)
    calc
      _ ≤ (4*|q*d|/H+A/H)*4/H :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (add_le_add le_rfl e) (by norm_num)) hp.le
      _ = _ := by ring
  have enough : 2*coeff q d A ≤ tail q d A*d := by
    have le : 2*coeff q d A/d ≤ tail q d A := le_add_of_nonneg_left (by positivity)
    exact (div_le_iff₀ hd).mp le
  refine (add_le_add_left h _).trans ?_
  rw [← le_sub_iff_add_le,
      show tail q d A/H-tail q d A/(H+d) = tail q d A*d/(H*(H+d)) by field_simp; ring,
      div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    _ ≤ coeff q d A*(2*H^2) := mul_le_mul_of_nonneg_left (by nlinarith) cn
    _ = 2*coeff q d A*H^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right enough (sq_nonneg _)

/-- The numerical requirements follow above one fixed threshold. -/
lemma high_enough (q C : ℝ) (hd : 0 < d) (ha : 0 ≤ A) :
    ∀ᶠ H : ℝ in atTop, 1 ≤ H ∧ d ≤ H ∧ 100*C+10*|q*Real.log H| ≤ H ∧
      4*|q*d|/H+A/H^2 ≤ d/2 := by
  let T := 1+20*|q|
  have ht : 0 < T := by unfold T; positivity
  have hq : 20*|q| ≤ T := by unfold T; linarith
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop d,
      eventually_ge_atTop (2*(100*C+10*|q| * Real.log T)),
      eventually_ge_atTop ((4*|q*d|+A)*2/d)] with H hh hh' hg hs
  have hp : 0 < H := by linarith
  refine ⟨hh,hh',?_,?_⟩
  · have l : Real.log H ≤ Real.log T + H/T := by
      linarith [log_bound hp ht, show (H-T)/T=H/T-1 by field_simp]
    have ln := mul_le_mul_of_nonneg_left l (abs_nonneg q)
    have frac : 20*|q| * (H/T) ≤ H := by
      rw [← mul_div_assoc, div_le_iff₀ ht, mul_comm _ H]
      exact mul_le_mul_of_nonneg_left hq hp.le
    rw [abs_mul, abs_of_nonneg (Real.log_nonneg hh)]
    linarith
  · have e : A/H^2 ≤ A/H := div_le_div_of_nonneg_left ha hp (by nlinarith)
    refine (add_le_add le_rfl e).trans ?_
    rw [← add_div,div_le_iff₀ hp]
    linarith [(div_le_iff₀ hd).mp hs]

end Fixed

namespace PrefixFamily

variable {G : Gauge} {p : Sheet G} {L : Side} (F : PrefixFamily p L)

abbrev grid (i : ℕ) := F.bar+i*rise G L

abbrev Readings := ∀ N v, Reading (F.levels N) v

/-- Only one-point bounds and the one-step error on segments already
in band. The prefix of length N is used for the trial starting at N. -/
structure LocalBounds (Z : F.Readings) (q W A : ℝ) (s : ℕ) : Prop where
  nonneg : 0 ≤ A
  close N v k (T : Trail (F.levels N) v) : s ≤ k → Competes (F.R N) v N k T →
    ∀ i, k ≤ i → i ≤ N → |Z N v i (T i) - (T i).beta| ≤ A
  top N v k (T : Trail (F.levels N) v) : s ≤ k → Competes (F.R N) v N k T →
    k ≤ N → |Z N v N (T N) - (T N).beta - W| ≤ A/F.grid N
  step N v k (T : Trail (F.levels N) v) : s ≤ k → Competes (F.R N) v N k T →
    ∀ i, k ≤ i → i < N →
      |Z N v i (T i) - Z N v (i+1) (T (i+1)) + rise G L -
        q*rise G L/Z N v (i+1) (T (i+1))| ≤ A/F.grid i^2

lemma positive (hG : G.Simple) (h : Large p p.first L) : 0 < rise G L := by
  have := h.size
  exact mul_pos (Gauge.slopeConstant_pos hG) (Real.log_pos
    (by exact_mod_cast (show 1 < L.val by omega)))

lemma above (hG : G.Simple) : Tendsto F.grid atTop atTop := by
  have hd := positive hG F.large
  exact tendsto_const_nhds.add_atTop (tendsto_natCast_atTop_atTop.atTop_mul_const hd)

lemma next (i : ℕ) : F.grid (i+1) = F.grid i + rise G L := by
  simp only [grid,Nat.cast_succ]; ring

variable {F} {q W A : ℝ} {s : ℕ} {Z : F.Readings}

/-- The telescoping error is a consequence, with a single threshold for all
depths, periods and input values. -/
theorem LocalBounds.budget (hG : G.Simple) (u : F.LocalBounds Z q W A s) :
    let d := rise G L
    ∀ᶠ m : ℕ in atTop, ∀ N v, m ≤ N →
      Controls (F.R N) (Z N v) m N q d W (bound q d A W)
        (fun i => A/F.grid i^2) (fun i => tail q d A/F.grid i) := by
  let d := rise G L
  let C := bound q d A W
  have hd : 0 < d := positive hG F.large
  have ha := u.nonneg
  obtain ⟨_,hc,hq,hl,hw,hb⟩ := multiples (q:=q) (W:=W) hd ha
  obtain ⟨n,hn⟩ := eventually_atTop.1
    ((F.above hG).eventually (high_enough q C hd ha))
  filter_upwards [eventually_ge_atTop n, eventually_ge_atTop s] with m hm hs
  intro N v hmN
  have eq (i : ℕ) (hi : i ≤ N) : Ht (F.levels N) i = F.grid i := F.hat N i hi
  refine ⟨hd,hc,hq,hw,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i hi _
    exact (div_le_self (tail_nn hd ha) (hn i (hm.trans hi)).1).trans hb
  · intro i hi hj
    rw [eq i hj]
    exact ⟨(hn i (hm.trans hi)).1,(hn i (hm.trans hi)).2.2.1⟩
  · intro i _ hi
    rw [F.block _ _ hi]
  · intro i _ hi
    exact (F.drift _ _ hi).trans (show d/4 ≤ d by linarith)
  · intro i hi hj
    obtain ⟨hh,hg,_,hz⟩ := hn i (hm.trans hi)
    rw [eq i hj.le,F.next]
    exact ⟨hz,telescope hh hg hd ha⟩
  · intro k T hk h i hi hj
    exact (u.close N v k T (hs.trans hk) h i hi hj).trans hl
  · intro k T hk h
    have hhs := hs.trans hk
    intro hn'
    have he := u.close N v k T hhs h N hn' le_rfl
    have hy : F.grid N/2 ≤ (T N).beta := by
      rw [← eq _ le_rfl]
      exact (h.prices _ hn' le_rfl).2.1
    have ⟨hh,_,high,_⟩ := hn N (hm.trans hmN)
    have hx : F.grid N/4 ≤ Z N v N (T N) := by
      change A ≤ C at hl
      linarith [abs_le.mp he, abs_nonneg (q*Real.log (F.grid N))]
    exact bare hh hd ha hx (by linarith) he (u.top N v k T hhs h hn')
  · intro k T hk h
    exact u.step N v k T (hs.trans hk) h

#print axioms LocalBounds.budget

end PrefixFamily
end YM.HS
