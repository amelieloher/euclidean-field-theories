import Meter
import Densities
import YM.Lattice.Crossing

/-!
A neighborhood fixed before all trials. Its log-density oscillation
is controlled for both the bare law and every possible last noisy push.
-/

set_option autoImplicit false
noncomputable section

namespace YM.HS.Flux

open Filter MeasureTheory Lattice Wilson RG RG.Shoot Native Set
open scoped Matrix.Norms.Frobenius InnerProductSpace Topology

variable {G : Gauge} {c f : Side} {ε x y : ℝ}

def Within (ε x y : ℝ) : Prop :=
  x ≤ Real.exp ε * y ∧ y ≤ Real.exp ε * x

lemma Within.mul (h : Within ε x y) {b : ℝ} (hb : 0 ≤ b) :
    Within ε (b*x) (b*y) := by
  constructor <;> rw [mul_left_comm] <;> exact mul_le_mul_of_nonneg_left (by first | exact h.1 | exact h.2) hb

lemma Within.div (h : Within ε x y) {b : ℝ} (hb : 0 ≤ b) :
    Within ε (x/b) (y/b) := by simpa only [div_eq_inv_mul] using h.mul (inv_nonneg.mpr hb)

lemma Within.gap (h : Within ε x y) (hx : 0 < x) (hy : 0 < y) :
    |Real.log x - Real.log y| ≤ ε := by
  have a := Real.log_le_log hx h.1
  have b := Real.log_le_log hy h.2
  rw [Real.log_mul (Real.exp_pos _).ne' hy.ne',Real.log_exp] at a
  rw [Real.log_mul (Real.exp_pos _).ne' hx.ne',Real.log_exp] at b
  rw [abs_le]
  constructor <;> linarith

lemma Within.sum {ι : Type*} [Fintype ι] {u v : ι → ℝ} (h : ∀ i, Within ε (u i) (v i)) :
    Within ε (∑ i, u i) (∑ i, v i) := by
  constructor <;> rw [Finset.mul_sum]
  · exact Finset.sum_le_sum fun i _ => (h i).1
  · exact Finset.sum_le_sum fun i _ => (h i).2

lemma Within.integrate {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {u v : α → ℝ} (hu : Integrable u μ) (hv : Integrable v μ)
    (h : ∀ i, Within ε (u i) (v i)) :
    Within ε (∫ i, u i ∂μ) (∫ i, v i ∂μ) := by
  constructor <;> rw [← integral_const_mul]
  · exact integral_mono hu (hv.const_mul _) fun i => (h i).1
  · exact integral_mono hv (hu.const_mul _) fun i => (h i).2

lemma tube {K X : Type*} [TopologicalSpace K] [TopologicalSpace X]
    {D : Set K} (hd : IsCompact D) (F : K → X → ℝ) (hc : Continuous (Function.uncurry F))
    (hf : ∀ k x, 0 < F k x) (x : X) (he : 0 < ε) :
    ∀ᶠ y in 𝓝 x, ∀ k ∈ D, Within ε (F k y) (F k x) := by
  let U := {z : K × X | F z.1 z.2 < Real.exp ε * F z.1 x ∧ F z.1 x < Real.exp ε * F z.1 z.2}
  have ho : IsOpen U := by
    have H : Continuous (fun z : K × X => F z.1 x) := hc.comp (continuous_fst.prodMk continuous_const)
    exact (isOpen_lt hc (continuous_const.mul H)).inter (isOpen_lt H (continuous_const.mul hc))
  have sub : D ×ˢ ({x} : Set X) ⊆ U := by
    rintro ⟨k,y⟩ ⟨_,rfl : y=x⟩
    have h := lt_mul_of_one_lt_left (hf k y) (Real.one_lt_exp_iff.mpr he)
    exact ⟨h,h⟩
  obtain ⟨_,V,_,hv,hD,hx,h⟩ := generalized_tube_lemma hd isCompact_singleton ho sub
  filter_upwards [hv.mem_nhds (hx (mem_singleton _))] with y hy k hk
  have hy' := h (show (k,y) ∈ _ from ⟨hD hk,hy⟩)
  exact ⟨hy'.1.le,hy'.2.le⟩

private def rawNoise (S : StepData c f) (z : ℝ × Config G c) (X : Config G c) :=
  ∏ b, S.penaltyWeight z.1 (X b * (z.2 b)⁻¹)

private theorem noise_within (S : StepData c f) (B : ℝ) (X : Config G c) (he : 0 < ε) :
    ∀ᶠ Y in 𝓝 X, ∀ β ∈ Icc 0 B, ∀ Q : Config G c,
      Within ε (S.noise β Q Y) (S.noise β Q X) := by
  have hc : Continuous (Function.uncurry (rawNoise (G:=G) S)) := by
    unfold Function.uncurry rawNoise StepData.penaltyWeight
    fun_prop
  have hp (z) (Y : Config G c) : 0 < rawNoise S z Y :=
    Finset.prod_pos fun _ _ => Real.exp_pos _
  filter_upwards [tube (isCompact_Icc (a:=0) (b:=B) |>.prod isCompact_univ)
    (rawNoise S) hc hp X he] with Y hy β hβ Q
  have h := hy (β,Q) ⟨hβ,mem_univ _⟩
  simp only [StepData.noise,Finset.prod_mul_distrib]
  exact h.mul (Finset.prod_nonneg fun _ _ => (inv_pos.mpr (S.penaltyZ_pos _)).le)

variable {a : Levels G} {R : Recipe a} {v N k i : ℕ} {T : Trail a v}

def near (a : Levels G) (v i : ℕ) (X : Config G (a.S.side i v)) (ε : ℝ) :
    Set (Config G (a.S.side i v)) :=
  {Y | (∀ β ∈ Icc 0 (2*H a i), Within ε (bare β Y) (bare β X)) ∧
    ∀ β ∈ Icc 0 (2*H a (i+1)), ∀ Q : Config G (a.S.side i v),
      Within ε ((a.clock.op i v).noise β Q Y) ((a.clock.op i v).noise β Q X)}

theorem neighborhood (X : Config G (a.S.side i v)) (he : 0 < ε) : near a v i X ε ∈ 𝓝 X := by
  have hc : Continuous (Function.uncurry (bare (G:=G) (n:=a.S.side i v))) := by
    unfold Function.uncurry bare
    fun_prop
  exact inter_mem (tube isCompact_Icc _ hc (fun _ _ => bare_pos ..) X he)
    (noise_within _ _ X he)

private lemma cap (trial : Competes R v N k T) (hk : k ≤ i) (hn : i ≤ N) :
    (T i).beta ∈ Icc 0 (2*H a i) := by
  have w := (trial.prices _ hk hn).2
  exact ⟨(half_pos (zero_lt_one.trans (a.fits.delayed i))).le.trans w.1,w.2⟩

theorem stability (trial : Competes R v N k T) (hk : k ≤ i) (hn : i ≤ N)
    {X Y : Config G (a.S.side i v)} (h : Y ∈ near a v i X ε) :
    Within ε ((T i).eval Y) ((T i).eval X) := by
  rcases hn.eq_or_lt with e|e
  · subst i
    rw [trial.fromTop.raw]
    exact h.1 _ (cap trial hk le_rfl)
  let S := a.clock.op i v
  have g := (native trial _ (show k ≤ i+1 by omega) e).1
  have hi := g.bounded.integrable (prior G _)
  rw [(trial.persists _ hk e).link]
  refine Within.integrate (StepData.push_slice (a.transition_mass ..) Y _ hi)
    (StepData.push_slice (a.transition_mass ..) X _ hi) ?_
  intro U
  simp only [smul_eq_mul,mul_comm _ ((T (i+1)).eval U)]
  apply Within.mul _ (g.pos U).le
  exact Within.sum fun t => (h.2 _ (cap trial (by omega) e) (S.prediction U t)).mul
    (S.likelihood_pos U t)

theorem invariant (trial : Competes R v N k T) (hk : k ≤ i) (hn : i ≤ N) :
    GaugeInvariant (T i).eval := by
  induction hn using Nat.decreasingInduction with
  | self =>
    rw [trial.fromTop.raw]
    exact fun _ _ => bare_gauge ..
  | of_succ j hj ih =>
    let S := a.clock.op j v
    intro t X
    let r := t ∘ S.ratio.parent
    have te : r ∘ S.ratio.embed = t := funext fun x => by simp [r,Ratio.embed_parent]
    let F (U) := S.density (T (j+1)).beta U (gauge t X) • (T (j+1)).eval U
    have hi : Integrable F (prior G _) := StepData.push_slice (a.transition_mass ..) _ _
      ((native trial _ (show k ≤ j+1 by omega) hj).1.bounded.integrable _)
    have hmap := prior_gauge r
    have hu := integral_map (f:=F) hmap.aemeasurable
      (hmap.map_eq.symm ▸ hi.aestronglyMeasurable)
    rw [hmap.map_eq] at hu
    rw [(trial.persists _ hk hj).link]
    refine hu.trans ?_
    apply integral_congr_ae
    filter_upwards with U
    have hz := (a.blocks j v).gauge (T (j+1)).beta U X r
    change S.density _ _ (gauge (r ∘ S.ratio.embed) X) = _ at hz
    rw [te] at hz
    exact congrArg₂ (· • ·) hz (ih (by omega) r U)

#print axioms stability
#print axioms invariant

end YM.HS.Flux
