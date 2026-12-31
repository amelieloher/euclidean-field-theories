module

public import SigmaModel.Statements.Cal.Assembly
public import SigmaModel.Statements.Cal.Support
import SigmaModel.Proofs.Cal.RelativeTail.Arithmetic
import SigmaModel.Proofs.Cal.RelativeTail.InitialMove
import SigmaModel.Proofs.Cal.RelativeTail.Lp
import SigmaModel.Proofs.Cal.RelativeTail.Restart
import SigmaModel.Proofs.Cal.RelativeTail.Telescope

/-!
# `CalScalarRelativeTail`, the telescoped long tail before calibration, P2:L5064–5081

The relative error at level `i` is the undoing of the initial cutoff plus the mean defects of
the steps below `i` (`relative_telescope`). The product ratios grow polynomially in the
strength (`CalProductRatio`). Every mean defect has a long lag, so `CalScalarLong` makes it
smaller than any power of its strength, and the powers add to the required one. The undoing has
probability `O(e^{-cβ})` by `l.hist.inverse`. The lag multiplier depends on the clock constant
only. Open inputs: `CalScalarLong`, `CalProductRatio`, `CalReverseStepSupport`.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace SigmaModel

open SigmaModel.Compact SigmaModel.Stiff SigmaModel.Cal
open SigmaModel.CalScalarRelativeTail

namespace CalScalarRelativeTail

/-- The arithmetic average of functions with a common `L^p` bound has the same bound. -/
private theorem average_bound {s : Schedule} {hs : s.Valid} {Ω V : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {μ : Measure Ω} {p : ℝ≥0} (hp : 1 ≤ p)
    (i j : Fin (s.J+1)) (y : s.LevelSite true j) (f : Ω → s.LevelSite true i → V) (c : ℝ)
    (hc : 0 ≤ c) (hf : ∀ x, MemLp (fun r => f r x) (p : ℝ≥0∞) μ ∧
      euclidLp μ p (fun r => f r x) ≤ c) :
    MemLp (fun r => average s hs true i j (f r) y) (p : ℝ≥0∞) μ ∧
      euclidLp μ p (fun r => average s hs true i j (f r) y) ≤ c := by
  set A := descendants s hs true i j {y} with hA
  have he : (fun r => average s hs true i j (f r) y) =
      fun r => ∑ x ∈ A, (A.card : ℝ)⁻¹ • f r x := by
    funext r
    rw [← Finset.smul_sum]
    rfl
  rw [he]
  have h := euclidLp_sum_smul_le (μ := μ) hp A (fun _ => (A.card : ℝ)⁻¹) (fun _ => c)
    (fun x r => f r x) (fun x _ => (hf x).1) (fun x _ => (hf x).2)
  refine ⟨h.1, h.2.trans ?_⟩
  rw [Finset.sum_const, nsmul_eq_mul, abs_of_nonneg (by positivity), ← mul_assoc]
  exact mul_le_of_le_one_left hc (mul_inv_le_one (a := (A.card : ℝ)))

private theorem euclidLp_add {Ω V : Type*} [MeasurableSpace Ω] [NormedAddCommGroup V]
    {μ : Measure Ω} {p : ℝ≥0} (hp : 1 ≤ p) {f g : Ω → V} (hf : MemLp f (p : ℝ≥0∞) μ)
    (hg : MemLp g (p : ℝ≥0∞) μ) :
    euclidLp μ p (fun r => f r + g r) ≤ euclidLp μ p f + euclidLp μ p g := by
  unfold euclidLp
  rw [← ENNReal.toReal_add hf.eLpNorm_ne_top hg.eLpNorm_ne_top]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hf.eLpNorm_ne_top, hg.eLpNorm_ne_top⟩)
    (eLpNorm_add_le (by exact_mod_cast hp))

/-- Comparisons of the strengths of the clock, with one constant `K`. -/
private structure Strengths (s : Schedule) (b : ℤ → ℝ) (K : ℝ) : Prop where
  one_le : 1 ≤ K
  initial : b 0 = s.β
  one_le_b : ∀ k : ℕ, k ≤ s.J → 1 ≤ b k
  lower : ∀ k : ℕ, k ≤ s.J → s.H + (s.J-k : ℕ) ≤ K * b k
  upper : ∀ k : ℕ, k ≤ s.J → b k ≤ K * (s.H + (s.J-k : ℕ))

private theorem strengths {s : Schedule} {hs : s.Valid} {D : Chain s hs} {C C₁ c ρ : ℝ}
    (hC : 0 < C) (h : D.ClockBounds C C₁ c ρ) (hH : 1 ≤ s.H) :
    Strengths s D.b (max C 1) := by
  have hK : 0 < max C 1 := lt_max_of_lt_right one_pos
  have hpos : ∀ k : ℕ, 0 ≤ s.H + (s.J-k : ℕ) := fun k =>
    add_nonneg (by linarith) (Nat.cast_nonneg _)
  refine ⟨le_max_right _ _, h.1.2.1, fun k hk => hH.trans (h.2.2.1 k hk), fun k hk => ?_,
    fun k hk => ?_⟩
  · have h1 := (h.2.2.2.2.1 k hk).2.1
    rw [div_le_iff₀ hC, mul_comm] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (zero_le_one.trans (hH.trans (h.2.2.1 k hk))))
  · exact (h.2.2.2.2.1 k hk).2.2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hpos k))

/-- The strengths below level `i`, in terms of the strength at level `i`. -/
private theorem Strengths.below {s : Schedule} {b : ℤ → ℝ} {K : ℝ} (h : Strengths s b K)
    (hH : 1 ≤ s.H) (i k t : ℕ) (hi : i ≤ s.J) (hk : k + 1 + t = i) :
    b k ≤ 2 * K ^ 2 * b (k+1 : ℕ) ∧ b i + t ≤ K ^ 2 * b (k+1 : ℕ) ∧
      b (k+1 : ℕ) ≤ K ^ 2 * (b i + t) := by
  have hK := h.one_le
  have hK0 : 0 ≤ K := zero_le_one.trans hK
  have h1 : ((s.J-(k+1) : ℕ) : ℝ) = (s.J-i : ℕ) + t := by
    rw [← Nat.cast_add]
    congr 1
    omega
  have h0 : ((s.J-k : ℕ) : ℝ) = (s.J-(k+1) : ℕ) + 1 := by
    rw [← Nat.cast_add_one]
    congr 1
    omega
  have hn : (0 : ℝ) ≤ (s.J-(k+1) : ℕ) := Nat.cast_nonneg _
  have ht : (0 : ℝ) ≤ t := Nat.cast_nonneg _
  have hbi := h.one_le_b i hi
  have lk := h.lower (k+1) (by omega)
  have uk := h.upper (k+1) (by omega)
  have u := h.upper k (by omega)
  have li := h.lower i hi
  have ui := h.upper i hi
  refine ⟨?_, ?_, ?_⟩
  · have h2 : b k ≤ K * (2 * (K * b (k+1 : ℕ))) :=
      u.trans (mul_le_mul_of_nonneg_left (by rw [h0]; linarith) hK0)
    exact h2.trans_eq (by ring)
  · have h2 : b i + t ≤ K * (s.H + (s.J-(k+1) : ℕ)) := by
      have h3 : (t : ℝ) ≤ K * t := le_mul_of_one_le_left ht hK
      rw [h1]
      nlinarith
    refine h2.trans ?_
    rw [sq, mul_assoc]
    exact mul_le_mul_of_nonneg_left lk hK0
  · refine uk.trans ?_
    rw [sq, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hK0
    have h3 : (t : ℝ) ≤ K * t := le_mul_of_one_le_left ht hK
    rw [h1]
    nlinarith

/-- The strength at level zero dominates all others. -/
private theorem Strengths.le_initial {s : Schedule} {b : ℤ → ℝ} {K : ℝ} (h : Strengths s b K)
    (i : ℕ) (hi : i ≤ s.J) : b i ≤ K ^ 2 * s.β := by
  have hK0 : 0 ≤ K := zero_le_one.trans h.one_le
  have h0 := h.lower 0 (Nat.zero_le _)
  rw [Nat.cast_zero, h.initial, Nat.sub_zero] at h0
  refine (h.upper i hi).trans ?_
  rw [sq, mul_assoc]
  refine mul_le_mul_of_nonneg_left (le_trans ?_ h0) hK0
  exact add_le_add le_rfl (Nat.cast_le.mpr (Nat.sub_le _ _))

/-- Undoing the initial cutoff is negligible to every polynomial order, also after the
ratio of products. -/
private theorem initial_term {β x B c Cr A M K Ku q : ℝ} (hβ : 1 ≤ β) (hx : 1 ≤ x)
    (hxβ : x ≤ K ^ 2 * β) (hK : 1 ≤ K) (hB : 0 < B) (hCr : 0 < Cr) (hM : 0 < M)
    (hq : 1 ≤ q)
    (hKu : ∀ y : ℝ, 0 ≤ y → y ^ (A+M+2) * Real.exp (-(c/q) * y) ≤ Ku) :
    Cr * β ^ A * (2 * (B * Real.exp (-c * β)) ^ (1/q)) ≤
      Cr * 2 * max B 1 * Ku * (K ^ 2) ^ (M+2) * x ^ (-(M+2)) := by
  have hβ0 : 0 < β := zero_lt_one.trans_le hβ
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  have hK0 : 0 < K := zero_lt_one.trans_le hK
  have hKu0 : 0 ≤ Ku := le_trans (by positivity) (hKu β hβ0.le)
  have h1 : (B * Real.exp (-c * β)) ^ (1/q) ≤ max B 1 * Real.exp (-(c/q) * β) := by
    rw [Real.mul_rpow hB.le (Real.exp_pos _).le, ← Real.exp_mul]
    have he : -c * β * (1/q) = -(c/q) * β := by ring
    rw [he]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    refine (Real.rpow_le_rpow hB.le (le_max_left B 1) (by positivity)).trans ?_
    refine (Real.rpow_le_rpow_of_exponent_le (le_max_right B 1) ?_).trans_eq (Real.rpow_one _)
    exact (div_le_one hq0).mpr hq
  have h2 : β ^ A * Real.exp (-(c/q) * β) ≤ Ku * β ^ (-(M+2)) := by
    have h := mul_le_mul_of_nonneg_right (hKu β hβ0.le) (Real.rpow_nonneg hβ0.le (-(M+2)))
    refine le_trans (le_of_eq ?_) h
    rw [mul_right_comm, ← Real.rpow_add hβ0]
    congr 2
    ring
  have h3 : β ^ (-(M+2)) ≤ (K ^ 2) ^ (M+2) * x ^ (-(M+2)) := by
    have h := Real.rpow_le_rpow_of_nonpos (div_pos hx0 (by positivity : (0 : ℝ) < K ^ 2))
      (show x / K ^ 2 ≤ β by rw [div_le_iff₀ (by positivity), mul_comm]; exact hxβ)
      (show -(M+2) ≤ 0 by linarith)
    refine h.trans_eq ?_
    rw [Real.div_rpow hx0.le (by positivity), Real.rpow_neg (sq_nonneg K), div_inv_eq_mul,
      mul_comm]
  calc Cr * β ^ A * (2 * (B * Real.exp (-c * β)) ^ (1/q))
      ≤ Cr * β ^ A * (2 * (max B 1 * Real.exp (-(c/q) * β))) := by gcongr
    _ = Cr * 2 * max B 1 * (β ^ A * Real.exp (-(c/q) * β)) := by ring
    _ ≤ Cr * 2 * max B 1 * (Ku * ((K ^ 2) ^ (M+2) * x ^ (-(M+2)))) := by
        refine mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_left h3 hKu0)) ?_
        positivity
    _ = _ := by ring

/-- One mean defect, weighted by its ratio of products. -/
private theorem defect_term {ρ Cr Cl A M K x bk bk' t : ℝ} (hρ : ρ ≤ Cr * (bk / x) ^ A)
    (hx : 1 ≤ x) (hbk : 1 ≤ bk) (hbk' : 1 ≤ bk') (ht : 0 ≤ t) (hK : 1 ≤ K)
    (hCr : 0 < Cr) (hCl : 0 < Cl) (hA : 0 < A) (hM : 0 < M)
    (h1 : bk ≤ 2 * K ^ 2 * bk') (h2 : x + t ≤ K ^ 2 * bk') :
    ρ * (Cl * bk' ^ (-(M+A+3))) ≤
      Cr * Cl * (2 * K ^ 2) ^ A * (K ^ 2) ^ (M+3) * (x+t) ^ (-(M+3)) := by
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  have hbk0 : 0 ≤ bk := zero_le_one.trans hbk
  have hbk'0 : 0 < bk' := zero_lt_one.trans_le hbk'
  have hK0 : 0 < K := zero_lt_one.trans_le hK
  have h3 : (bk / x) ^ A ≤ (2 * K ^ 2) ^ A * bk' ^ A := by
    rw [← Real.mul_rpow (by positivity) hbk'0.le]
    exact Real.rpow_le_rpow (div_nonneg hbk0 hx0.le) ((div_le_self hbk0 hx).trans h1) hA.le
  have h4 : bk' ^ (-(M+3)) ≤ (K ^ 2) ^ (M+3) * (x+t) ^ (-(M+3)) := by
    have hxt : 0 < x + t := add_pos_of_pos_of_nonneg hx0 ht
    have h := Real.rpow_le_rpow_of_nonpos (div_pos hxt (by positivity : (0 : ℝ) < K ^ 2))
      (show (x+t) / K ^ 2 ≤ bk' by rw [div_le_iff₀ (by positivity), mul_comm]; exact h2)
      (show -(M+3) ≤ 0 by linarith)
    refine h.trans_eq ?_
    rw [Real.div_rpow hxt.le (by positivity), Real.rpow_neg (sq_nonneg K), div_inv_eq_mul,
      mul_comm]
  have h5 : bk' ^ A * bk' ^ (-(M+A+3)) = bk' ^ (-(M+3)) := by
    rw [← Real.rpow_add hbk'0]
    congr 1
    ring
  calc ρ * (Cl * bk' ^ (-(M+A+3)))
      ≤ Cr * ((2 * K ^ 2) ^ A * bk' ^ A) * (Cl * bk' ^ (-(M+A+3))) :=
        mul_le_mul_of_nonneg_right (hρ.trans (mul_le_mul_of_nonneg_left h3 hCr.le))
          (by positivity)
    _ = Cr * Cl * (2 * K ^ 2) ^ A * (bk' ^ A * bk' ^ (-(M+A+3))) := by ring
    _ ≤ Cr * Cl * (2 * K ^ 2) ^ A * ((K ^ 2) ^ (M+3) * (x+t) ^ (-(M+3))) := by
        rw [h5]
        exact mul_le_mul_of_nonneg_left h4 (by positivity)
    _ = _ := by ring

/-- The sum over the steps below level `i`. -/
private theorem sum_below_le {J : ℕ} (i : ℕ) (a x : ℝ) (ha : 2 ≤ a) (hx : 1 ≤ x) :
    ∑ k ∈ Finset.univ.filter (fun k : Fin J => k.val < i),
        (x + (i-(k.val+1) : ℕ)) ^ (-a) ≤ 2 * x ^ (-(a-1)) := by
  set F := Finset.univ.filter (fun k : Fin J => k.val < i) with hF
  have hinj : Set.InjOn (fun k : Fin J => i-(k.val+1)) F := by
    intro k hk l hl h
    have hk' : k.val < i := (Finset.mem_filter.mp hk).2
    have hl' : l.val < i := (Finset.mem_filter.mp hl).2
    exact Fin.ext (by dsimp only at h; omega)
  have hsub : F.image (fun k : Fin J => i-(k.val+1)) ⊆ Finset.range i := by
    intro t ht
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp ht
    have hk' : k.val < i := (Finset.mem_filter.mp hk).2
    exact Finset.mem_range.mpr (by omega)
  rw [← Finset.sum_image (f := fun t : ℕ => (x + t) ^ (-a)) hinj]
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun t _ _ => ?_).trans
    (sum_rpow_neg_le a x ha hx i)
  exact Real.rpow_nonneg (add_nonneg (zero_le_one.trans hx) (Nat.cast_nonneg _)) _

/-- The microscopic spin and the first field differ with small probability in `L^p`. -/
private theorem undo_bound {s : Schedule} {hs : s.Valid} {D : Chain s hs} {r : Rules}
    {E : Reference D true} (hE : E.Valid r)
    (hstep : ∀ (i : Fin s.J), ∀ V ∈ levelSupport D r.t true i.succ,
      (E.reverse.steps i : Kernel (Level s true i.succ) (Level s true i.castSucc)) V
        (levelSupport D r.t true i.castSucc)ᶜ = 0)
    (w : Fin (s.J+1)) (ν : Measure (Level s true w))
    (hν : Cal.Supported ν (levelSupport D r.t true w)) (p : ℝ≥0) (hp : 1 ≤ p) (δ : ℝ)
    (hδ : 0 ≤ δ) (x : s.LevelSite true 0)
    (hmove : ∀ V ∈ levelSupport D r.t true 0,
      E.reverse.initial V {q | q x ≠ V x} ≤ ENNReal.ofReal δ) :
    MemLp (fun v : Run s true => (v.q x : Amb s.n) - (v.v 0 x : Amb s.n)) (p : ℝ≥0∞)
        (E.restart w ν) ∧
      euclidLp (E.restart w ν) p (fun v => (v.q x : Amb s.n) - (v.v 0 x : Amb s.n)) ≤
        2 * δ ^ (1 / (p : ℝ)) := by
  have := hν.1
  have : IsMarkovKernel (E.givenV w) := hE.2.2.2.1.2.2.2.2.2.2.1 w
  have : IsProbabilityMeasure (E.restart w ν) := by
    unfold Reference.restart
    infer_instance
  have hq : Measurable (fun v : Run s true => v.q x) :=
    (measurable_pi_apply x).comp measurable_fst.fst
  have hv : Measurable (fun v : Run s true => v.v 0 x) :=
    (measurable_pi_apply x).comp ((measurable_pi_apply 0).comp measurable_fst.snd)
  refine euclidLp_sub_le_of_ne hp _ _ (measurable_subtype_coe.comp hq).aestronglyMeasurable
    (measurable_subtype_coe.comp hv).aestronglyMeasurable (fun _ => by simp) (fun _ => by simp)
    {v | v.q x ≠ v.v 0 x} (measurableSet_eq_fun hq hv).compl (fun v hv' => ?_) δ hδ
    (restart_moved_le hE hstep x _ hmove w ν hν)
  exact congrArg Subtype.val (not_not.mp hv')

end CalScalarRelativeTail

open CalScalarRelativeTail in
/-- `CalScalarRelativeTail` from the long arithmetic error, the product ratios and the support
of the reverse steps, P2:L5064–5081. -/
theorem CalScalarRelativeTail.proof_of (long : CalScalarLong.Stmt)
    (ratio : CalProductRatio.Stmt) (support : CalReverseStepSupport.Stmt) :
    CalScalarRelativeTail.Stmt := by
  unfold CalReverseStepSupport.Stmt at support
  unfold CalScalarLong.Stmt at long
  unfold CalProductRatio.Stmt at ratio
  unfold CalScalarRelativeTail.Stmt
  refine Cal.forLargeRules_mono ?_ (Cal.forLargeRules_and long ratio)
  rintro r hr ⟨⟨H₁, hH₁, long⟩, H₂, -, ratio⟩
  have hn : 3 ≤ r.n := hr.1
  obtain ⟨H₃, -, support⟩ := support r hr
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, hCL, -, -, hα, -, -, -, -, -, -, -, -, -,
    -, -, -, -, hCm, hcD, hcP, -⟩ := hr
  obtain ⟨Bm, cm, bm, hBm, hcm, -, hmove⟩ :=
    initial_move r.n hn r.α hα r.Cmove r.Pmove r.cDrop r.cPath r.s₀ hCm hcD hcP
  refine ⟨max (max H₁ H₂) (max H₃ bm),
    hH₁.trans ((le_max_left _ _).trans (le_max_left _ _)), ?_⟩
  intro b₀ Cz hb₀ hCz p hp M hM
  set K := max r.CL 1 with hKdef
  refine ⟨lagFactor K, lagFactor_pos K, ?_⟩
  intro Cp hCp
  obtain ⟨Cr, A, hCr, hA, ratio⟩ := ratio b₀ Cz hb₀ hCz
  obtain ⟨Cl, hCl, long⟩ := long b₀ Cz hb₀ hCz Cp hCp p hp (M+A+3) (by positivity)
  have hp' : (1 : ℝ) ≤ p := by exact_mod_cast hp
  obtain ⟨Ku, hKu0, hKu⟩ := exists_rpow_mul_exp_le (A+M+2) (cm/p) (by positivity)
    (div_pos hcm (zero_lt_one.trans_le hp'))
  have hK1 : 1 ≤ K := le_max_right _ _
  have hK0 : 0 < K := zero_lt_one.trans_le hK1
  set C₁ := Cr * 2 * max Bm 1 * Ku * (K ^ 2) ^ (M+2) with hC₁
  set C₂ := Cr * Cl * (2 * K ^ 2) ^ A * (K ^ 2) ^ (M+3) with hC₂
  have hC₁0 : 0 < C₁ := by
    have : 0 < max Bm 1 := lt_max_of_lt_right one_pos
    positivity
  have hC₂0 : 0 < C₂ := by positivity
  refine ⟨C₁ + C₂ * 2, by positivity, ?_⟩
  intro s hs D hH E hE z hz w ν hstart i j hij hjw hlag y
  have hHH₁ : H₁ ≤ s.H := ((le_max_left _ _).trans (le_max_left _ _)).trans hH
  have hHH₂ : H₂ ≤ s.H := ((le_max_right _ _).trans (le_max_left _ _)).trans hH
  have hH1 : 1 ≤ s.H := hH₁.trans hHH₁
  have hHH₃ : H₃ ≤ s.H := ((le_max_left _ _).trans (le_max_right _ _)).trans hH
  have hbmβ : bm ≤ s.β :=
    (((le_max_right _ _).trans (le_max_right _ _)).trans hH).trans hs.2.2.2.2.2.1
  have hβ : 1 ≤ s.β := hH1.trans hs.2.2.2.2.2.1
  have hD := hE.1
  have hnr : s.n = r.n := hD.1
  have hstr : Strengths s D.b K := strengths hCL hD.2.2.2.2.2.2.2.2.2.1 hH1
  have hiJ : i.val ≤ s.J := by omega
  set x := D.b i.val with hx
  have hx1 : 1 ≤ x := hstr.one_le_b i.val hiJ
  have hP : ∀ m : Fin (s.J+1), m ≤ i → 0 < calProduct s z i ∧
      calProduct s z m / calProduct s z i ≤ Cr * (D.b m.val / x) ^ A :=
    fun m hm => ratio s hs D hHH₂ E hE z hz m i hm
  have hPpos : ∀ m : Fin (s.J+1), 0 < calProduct s z m := fun m =>
    (ratio s hs D hHH₂ E hE z hz m m le_rfl).1
  have := hstart.1.1
  have : IsMarkovKernel (E.givenV w) := hE.2.2.2.1.2.2.2.2.2.2.1 w
  have : IsProbabilityMeasure (E.restart w ν) := by
    unfold Reference.restart
    infer_instance
  -- the reverse steps keep the closed supports
  have hsupp : ∀ (k : Fin s.J), ∀ V ∈ levelSupport D r.t true k.succ,
      (E.reverse.steps k : Kernel (Level s true k.succ) (Level s true k.castSucc)) V
        (levelSupport D r.t true k.castSucc)ᶜ = 0 := by
    intro k V hV
    let := (D.steps true k).order
    have h := ((support s hs D hHH₃ hD true k).1 V hV).2
    have hrev := hE.2.2.2.2.1.2.1 k V hV
    exact (congrFun (congrArg DFunLike.coe hrev) _).trans h
  -- the undoing of the initial cutoff
  set δ := Bm * Real.exp (-cm * s.β) with hδ
  have hδ0 : 0 ≤ δ := by positivity
  have hmv : ∀ x₀ : s.LevelSite true 0, ∀ V ∈ levelSupport D r.t true 0,
      E.reverse.initial V {q | q x₀ ≠ V x₀} ≤ ENNReal.ofReal δ := by
    intro x₀ V hV
    have hR : 3 ≤ s.sideAt true 0 := hs.2.2.2.2.2.2.2.2.1 true 0 (Nat.zero_le _)
    have : NeZero (s.sideAt true ((0 : Fin (s.J+1)) : ℕ)) := s.levelNeZero hs true 0
    have : NeZero (s.sideAt true 0) := s.levelNeZero hs true 0
    let : LinearOrder (InitialLabel (s.sideAt true 0)) := (D.initial true).order
    have hEq := (hD.2.2.2.2.2.2.1 true).2.1
    obtain ⟨hp₀, hsm, hstep, hb, -⟩ := hEq
    obtain ⟨radius, hin⟩ := hD.2.2.2.2.2.2.2.2.2.2.2.2
    have hinc := (hin true).1.incoming
    rw [← hnr] at hmove
    have h := hmove (s.sideAt true 0) hR (D.initial true).data r.t (hbmβ.trans hb.ge)
      hp₀ hsm hinc hstep V x₀
    rw [hb] at h
    have hrev := hE.2.2.2.2.1.1 V hV
    exact (congrFun (congrArg DFunLike.coe hrev) _).le.trans h
  have hundo := average_bound (μ := E.restart w ν) (hs := hs) hp 0 j y
    (fun (v : Run s true) x₀ => (v.q x₀ : Amb s.n) - (v.v 0 x₀ : Amb s.n))
    (2 * δ ^ (1 / (p : ℝ))) (mul_nonneg zero_le_two (Real.rpow_nonneg hδ0 _))
    (fun x₀ => undo_bound hE hsupp w ν hstart.1 p hp δ hδ0 x₀ (hmv x₀))
  -- the mean defects
  set F := Finset.univ.filter (fun k : Fin s.J => k.val < i.val) with hF
  have hdefect : ∀ k ∈ F, MemLp (fun v => meanDefect hs z k j v y) (p : ℝ≥0∞)
        (E.restart w ν) ∧
      euclidLp (E.restart w ν) p (fun v => meanDefect hs z k j v y) ≤
        Cl * (D.b (k.val+1 : ℕ)) ^ (-(M+A+3)) := by
    intro k hk
    have hki : k.val < i.val := (Finset.mem_filter.mp hk).2
    have hkj : k.succ ≤ j := Fin.le_def.mpr (by
      have := Fin.le_def.mp hij
      simp only [Fin.val_succ]
      omega)
    refine long s hs D hHH₁ E hE z hz w ν hstart k j hkj hjw ?_ y
    have hbelow := hstr.below hH1 i.val k.val (i.val-(k.val+1)) hiJ (by omega)
    have hb' := hstr.one_le_b (k.val+1) (by omega)
    have h := two_longLag_le K x (D.b (k.val+1 : ℕ)) (i.val-(k.val+1)) (j.val-i.val) hK1 hx1
      (zero_le_one.trans hb') hbelow.2.2 hlag
    have he : j.val - i.val + (i.val - (k.val+1)) = j.val - k.succ.val := by
      have := Fin.le_def.mp hij
      simp only [Fin.val_succ]
      omega
    rwa [he] at h
  have hsum := euclidLp_sum_smul_le (μ := E.restart w ν) hp F
    (fun k => calProduct s z k.castSucc / calProduct s z i)
    (fun k => Cl * (D.b (k.val+1 : ℕ)) ^ (-(M+A+3)))
    (fun k v => meanDefect hs z k j v y) (fun k hk => (hdefect k hk).1)
    (fun k hk => (hdefect k hk).2)
  have hsumle : ∑ k ∈ F, |calProduct s z k.castSucc / calProduct s z i| *
        (Cl * (D.b (k.val+1 : ℕ)) ^ (-(M+A+3))) ≤ C₂ * 2 * x ^ (-(M+2)) := by
    have h1 : ∀ k ∈ F, |calProduct s z k.castSucc / calProduct s z i| *
          (Cl * (D.b (k.val+1 : ℕ)) ^ (-(M+A+3))) ≤
        C₂ * (x + (i.val-(k.val+1) : ℕ)) ^ (-(M+3)) := by
      intro k hk
      have hki : k.val < i.val := (Finset.mem_filter.mp hk).2
      have hle : k.castSucc ≤ i := Fin.le_def.mpr (by simp only [Fin.val_castSucc]; omega)
      have hbelow := hstr.below hH1 i.val k.val (i.val-(k.val+1)) hiJ (by omega)
      rw [abs_of_nonneg (div_nonneg (hPpos _).le (hPpos _).le)]
      exact defect_term (hP k.castSucc hle).2 hx1 (hstr.one_le_b k.val (by omega))
        (hstr.one_le_b (k.val+1) (by omega)) (Nat.cast_nonneg _) hK1 hCr hCl hA hM
        hbelow.1 hbelow.2.1
    refine (Finset.sum_le_sum h1).trans ?_
    rw [← Finset.mul_sum, mul_assoc C₂ 2]
    refine mul_le_mul_of_nonneg_left ?_ hC₂0.le
    have h := sum_below_le (J := s.J) i.val (M+3) x (by linarith) hx1
    have he : -(M+3-1) = -(M+2) := by ring
    rwa [he] at h
  -- the weight of the undoing
  have hweight : |calProduct s z 0 / calProduct s z i| ≤ Cr * s.β ^ A := by
    rw [abs_of_nonneg (div_nonneg (hPpos _).le (hPpos _).le)]
    refine (hP 0 (Fin.zero_le _)).2.trans (mul_le_mul_of_nonneg_left ?_ hCr.le)
    have h0 : D.b ((0 : Fin (s.J+1)) : ℕ) = s.β := hstr.initial
    rw [h0]
    exact Real.rpow_le_rpow (div_nonneg (zero_le_one.trans hβ) (zero_le_one.trans hx1))
      (div_le_self (zero_le_one.trans hβ) hx1) hA.le
  -- assembly
  have he : (fun v : Run s true => (calProduct s z i)⁻¹ • v.X hs j y -
        average s hs true i j (fun x => (v.v i x : Amb s.n)) y) =
      fun v => (calProduct s z 0 / calProduct s z i) •
          average s hs true 0 j (fun x => (v.q x : Amb s.n) - (v.v 0 x : Amb s.n)) y +
        ∑ k ∈ F, (calProduct s z k.castSucc / calProduct s z i) • meanDefect hs z k j v y :=
    funext fun v => relative_telescope z i j (hPpos i).ne' v y
  have h0 := hundo.1.const_smul (calProduct s z 0 / calProduct s z i)
  rw [he]
  refine ⟨h0.add hsum.1, (euclidLp_add hp h0 hsum.1).trans ?_⟩
  have hfirst : euclidLp (E.restart w ν) p (fun v => (calProduct s z 0 / calProduct s z i) •
        average s hs true 0 j (fun x => (v.q x : Amb s.n) - (v.v 0 x : Amb s.n)) y) ≤
      C₁ * x ^ (-(M+2)) := by
    have h1 := euclidLp_sum_smul_le (μ := E.restart w ν) hp ({()} : Finset Unit)
      (fun _ => calProduct s z 0 / calProduct s z i) (fun _ => 2 * δ ^ (1 / (p : ℝ)))
      (fun _ v => average s hs true 0 j
        (fun x => (v.q x : Amb s.n) - (v.v 0 x : Amb s.n)) y)
      (fun _ _ => hundo.1) (fun _ _ => hundo.2)
    simp only [Finset.sum_singleton] at h1
    refine h1.2.trans ((mul_le_mul_of_nonneg_right hweight
      (mul_nonneg zero_le_two (Real.rpow_nonneg hδ0 _))).trans ?_)
    exact initial_term hβ hx1 (hstr.le_initial i.val hiJ) hK1 hBm hCr hM hp' hKu
  have hexp : -M-2 = -(M+2) := by ring
  rw [hexp, add_mul]
  exact add_le_add hfirst (hsum.2.trans hsumle)

end SigmaModel
