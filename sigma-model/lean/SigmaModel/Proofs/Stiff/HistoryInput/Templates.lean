module

public import SigmaModel.Defs.Compact.Tests
public import SigmaModel.Proofs.Stiff.HistoryInput.General
public import SigmaModel.Proofs.Compact.Truncation.PenaltyBasics
public import SigmaModel.Proofs.Compact.Minimum.Chart
public import SigmaModel.Proofs.Lift.FlatScore.JetBounds

/-!
# Uniform jets of the local terms for `CompactHistoryInput` (P2:L2440–2463)

The bond penalty, the block observation term and the quadratic reference term are
all of the form `q ⟪hat a, hat b⟫`. Their jets are bounded on a compact set, so
the constants do not depend on the grid.
-/

public section

namespace SigmaModel.CompactHistoryInput

open Compact LiftFlatScore

variable {n : ℕ}

/-- Every finite order is below the order of smoothness. -/
theorem natCast_le_smooth (m : ℕ) : (m : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) :=
  WithTop.coe_le_coe.mpr le_top

/-! ### The template `q ⟪hat a, hat b⟫` -/

/-- A scalar function of the cosine of the angle between two ambient vectors. -/
@[expose] noncomputable def angle (q : ℝ → ℝ) (z : Amb n × Amb n) : ℝ :=
  q (inner ℝ (hat z.1) (hat z.2))

theorem isOpen_angleDomain : IsOpen {z : Amb n × Amb n | z.1 ≠ 0 ∧ z.2 ≠ 0} :=
  (isOpen_ne_fun continuous_fst continuous_const).inter
    (isOpen_ne_fun continuous_snd continuous_const)

theorem angle_contDiffAt {q : ℝ → ℝ} (hq : ContDiff ℝ (↑(⊤ : ℕ∞)) q) {z : Amb n × Amb n}
    (h1 : z.1 ≠ 0) (h2 : z.2 ≠ 0) : ContDiffAt ℝ (↑(⊤ : ℕ∞)) (angle q) z := by
  have a : ContDiffAt ℝ (↑(⊤ : ℕ∞)) (fun z : Amb n × Amb n => hat z.1) z :=
    ContDiffAt.comp (g := hat) (f := Prod.fst) z
      (CompactMinimumTools.hat_contDiffAt h1) contDiffAt_fst
  have b : ContDiffAt ℝ (↑(⊤ : ℕ∞)) (fun z : Amb n × Amb n => hat z.2) z :=
    ContDiffAt.comp (g := hat) (f := Prod.snd) z
      (CompactMinimumTools.hat_contDiffAt h2) contDiffAt_snd
  exact hq.contDiffAt.comp z (a.inner ℝ b)

theorem angle_contDiffOn {q : ℝ → ℝ} (hq : ContDiff ℝ (↑(⊤ : ℕ∞)) q) :
    ContDiffOn ℝ (↑(⊤ : ℕ∞)) (angle (n := n) q) {z | z.1 ≠ 0 ∧ z.2 ≠ 0} :=
  fun _ hz => (angle_contDiffAt hq hz.1 hz.2).contDiffWithinAt

/-- One bound for the jets of `angle q` at a unit vector and a vector of length in
`[1/2, 1]`. -/
theorem angle_jets {q : ℝ → ℝ} (hq : ContDiff ℝ (↑(⊤ : ℕ∞)) q) (n : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ z : Amb n × Amb n, ‖z.1‖ = 1 → 1 / 2 ≤ ‖z.2‖ → ‖z.2‖ ≤ 1 →
      JetAt 9 (angle q) z C := by
  let K : Set (Amb n × Amb n) :=
    Metric.sphere 0 1 ×ˢ (Metric.closedBall 0 1 ∩ {b | 1 / 2 ≤ ‖b‖})
  have hK : IsCompact K := (isCompact_sphere _ _).prod
    ((isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_norm))
  obtain ⟨C, hC, h⟩ := JetAt.compact (r := 9) (f := angle (n := n) q) hK fun z hz => by
    have h1 : ‖z.1‖ = 1 := by simpa using hz.1
    have h2 : 1 / 2 ≤ ‖z.2‖ := hz.2.2
    refine (angle_contDiffAt hq ?_ ?_).of_le (natCast_le_smooth 9)
    · rw [← norm_pos_iff, h1]; norm_num
    · rw [← norm_pos_iff]; linarith
  refine ⟨C, hC, fun z h1 h2 h3 => h z ⟨?_, ?_, h2⟩⟩
  · simpa using h1
  · simpa using h3

/-- One bound for the jets of the normalization at unit vectors. -/
theorem hat_jets (n : ℕ) :
    ∃ H : ℝ, 1 ≤ H ∧ ∀ a : Amb n, ‖a‖ = 1 → JetAt 9 hat a H := by
  obtain ⟨H, hH, h⟩ := JetAt.compact (r := 9) (f := hat (n := n))
    (isCompact_sphere (0 : Amb n) 1) fun a ha => by
      have h1 : ‖a‖ = 1 := by simpa using ha
      refine (CompactMinimumTools.hat_contDiffAt ?_).of_le (natCast_le_smooth 9)
      rw [← norm_pos_iff, h1]; norm_num
  exact ⟨H, hH, fun a ha => h a (by simpa using ha)⟩

/-- A template read through a linear map: only the images of the directions matter. -/
theorem angle_linear {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {q : ℝ → ℝ}
    (hq : ContDiff ℝ (↑(⊤ : ℕ∞)) q) (L : E →L[ℝ] Amb n × Amb n) {w : E}
    (h1 : (L w).1 ≠ 0) (h2 : (L w).2 ≠ 0) (m : ℕ) (h : Fin m → E) :
    iteratedFDeriv ℝ m (angle q ∘ L) w h =
      iteratedFDeriv ℝ m (angle q) (L w) (fun j => L (h j)) :=
  iteratedFDeriv_comp_clm isOpen_angleDomain (angle_contDiffOn hq) L ⟨h1, h2⟩
    (natCast_le_smooth m) h

/-- A jet bound at directions of length at most one. -/
theorem abs_apply_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ}
    {x : E} {C : ℝ} (hf : JetAt 9 f x C) {m : ℕ} (hm : m ≤ 9) (h : Fin m → E)
    (hh : ∀ j, ‖h j‖ ≤ 1) : |iteratedFDeriv ℝ m f x h| ≤ C := by
  rw [← Real.norm_eq_abs]
  refine ((iteratedFDeriv ℝ m f x).le_opNorm h).trans ?_
  have hp : ∏ j, ‖h j‖ ≤ 1 := Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun j _ => hh j
  exact (mul_le_mul (hf.norm_le m hm) hp (by positivity) hf.nonneg).trans_eq (mul_one _)

/-! ### The template read through a weighted mean -/

section Mean

variable {ι X : Type*} [Fintype ι] [Fintype X] (i : ι) (e : X → ι) (c : X → ℝ)

/-- The spin at `i` and the weighted mean of the normalized spins at the sites `e x`. -/
@[expose] noncomputable def meanMap (w : ι → Amb n) : Amb n × Amb n :=
  (w i, ∑ x, c x • hat (w (e x)))

/-- Where the block term is smooth. -/
@[expose] def meanDomain : Set (ι → Amb n) :=
  {w | (w i ≠ 0 ∧ ∀ x, c x ≠ 0 → w (e x) ≠ 0) ∧ (meanMap i e c w).2 ≠ 0}

private theorem mean_contDiffAt {w : ι → Amb n} (hw : ∀ x, c x ≠ 0 → w (e x) ≠ 0) :
    ContDiffAt ℝ (↑(⊤ : ℕ∞)) (fun w : ι → Amb n => ∑ x, c x • hat (w (e x))) w := by
  refine ContDiffAt.sum fun x _ => ?_
  by_cases hx : c x = 0
  · simp only [hx, zero_smul]; exact contDiffAt_const
  · exact (ContDiffAt.comp (g := hat) (f := fun w : ι → Amb n => w (e x)) w
      (CompactMinimumTools.hat_contDiffAt (hw x hx))
      (contDiff_apply ℝ (Amb n) (e x)).contDiffAt).const_smul _

theorem isOpen_meanDomain : IsOpen (meanDomain (n := n) i e c) := by
  have h1 : IsOpen {w : ι → Amb n | w i ≠ 0 ∧ ∀ x, c x ≠ 0 → w (e x) ≠ 0} := by
    refine (isOpen_ne_fun (continuous_apply i) continuous_const).inter ?_
    have h : IsOpen (⋂ x, {w : ι → Amb n | c x ≠ 0 → w (e x) ≠ 0}) := by
      refine isOpen_iInter_of_finite fun x => ?_
      by_cases hx : c x = 0
      · simp [hx]
      · simpa [hx] using
          isOpen_ne_fun (continuous_apply (e x)) (continuous_const (y := (0 : Amb n)))
    have heq : {w : ι → Amb n | ∀ x, c x ≠ 0 → w (e x) ≠ 0} =
        ⋂ x, {w | c x ≠ 0 → w (e x) ≠ 0} := by
      ext w
      rw [Set.mem_iInter]
      rfl
    change IsOpen {w : ι → Amb n | ∀ x, c x ≠ 0 → w (e x) ≠ 0}
    rw [heq]
    exact h
  have h2 : ContinuousOn (fun w : ι → Amb n => (meanMap i e c w).2)
      {w | w i ≠ 0 ∧ ∀ x, c x ≠ 0 → w (e x) ≠ 0} := fun w hw =>
    (mean_contDiffAt e c hw.2).continuousAt.continuousWithinAt
  exact h2.isOpen_inter_preimage h1 isOpen_ne

theorem block_contDiffOn {q : ℝ → ℝ} (hq : ContDiff ℝ (↑(⊤ : ℕ∞)) q) :
    ContDiffOn ℝ (↑(⊤ : ℕ∞)) (angle q ∘ meanMap (n := n) i e c) (meanDomain i e c) := by
  intro w hw
  have hm : ContDiffAt ℝ (↑(⊤ : ℕ∞)) (meanMap (n := n) i e c) w :=
    (contDiff_apply ℝ (Amb n) i).contDiffAt.prodMk (mean_contDiffAt e c hw.1.2)
  exact ((angle_contDiffAt hq (z := meanMap i e c w) hw.1.1 hw.2).comp w hm).contDiffWithinAt

/-- Coordinates which the block term reads. -/
@[expose] def Reads (k : ι) : Prop := k = i ∨ ∃ x, c x ≠ 0 ∧ e x = k

open Classical in
/-- The projection onto the coordinates which are read. -/
private noncomputable def readProj : (ι → Amb n) →L[ℝ] (ι → Amb n) :=
  ContinuousLinearMap.pi fun k => if Reads i e c k then ContinuousLinearMap.proj k else 0

omit [Fintype ι] [Fintype X] in
private theorem readProj_apply [DecidablePred (Reads i e c)] (w : ι → Amb n) (k : ι) :
    readProj i e c w k = if Reads i e c k then w k else 0 := by
  classical
  by_cases hk : Reads i e c k <;> simp [readProj, hk]

omit [Fintype ι] in
private theorem meanMap_readProj (w : ι → Amb n) :
    meanMap i e c (readProj i e c w) = meanMap i e c w := by
  classical
  refine Prod.ext ?_ (Finset.sum_congr rfl fun x _ => ?_)
  · change readProj i e c w i = w i
    rw [readProj_apply, ite_eq_left (show Reads i e c i from .inl rfl)]
  · by_cases hx : c x = 0
    · simp [hx]
    · rw [readProj_apply, ite_eq_left (show Reads i e c (e x) from .inr ⟨x, hx, rfl⟩)]

private theorem block_project {q : ℝ → ℝ} (hq : ContDiff ℝ (↑(⊤ : ℕ∞)) q) {w : ι → Amb n}
    (hw : w ∈ meanDomain i e c) (m : ℕ) (h : Fin m → ι → Amb n) :
    iteratedFDeriv ℝ m (angle q ∘ meanMap i e c) w h =
      iteratedFDeriv ℝ m (angle q ∘ meanMap i e c) (readProj i e c w)
        (fun j => readProj i e c (h j)) := by
  classical
  have hP : readProj i e c w ∈ meanDomain i e c := by
    refine ⟨⟨?_, fun x hx => ?_⟩, ?_⟩
    · rw [readProj_apply, ite_eq_left (show Reads i e c i from .inl rfl)]; exact hw.1.1
    · rw [readProj_apply, ite_eq_left (show Reads i e c (e x) from .inr ⟨x, hx, rfl⟩)]
      exact hw.1.2 x hx
    · rw [meanMap_readProj]; exact hw.2
  have key := iteratedFDeriv_comp_clm (isOpen_meanDomain i e c) (block_contDiffOn i e c hq)
    (readProj i e c) hP (natCast_le_smooth m) h
  have he : (angle q ∘ meanMap i e c) ∘ readProj (n := n) i e c = angle q ∘ meanMap i e c :=
    funext fun z => congrArg (angle q) (meanMap_readProj i e c z)
  rwa [he] at key

/-- A direction outside the block gives no derivative. -/
theorem block_eq_zero {q : ℝ → ℝ} (hq : ContDiff ℝ (↑(⊤ : ℕ∞)) q) [DecidableEq ι]
    {w : ι → Amb n} (hw : w ∈ meanDomain i e c) {m : ℕ} (I : Fin m → ι) (v : Fin m → Amb n)
    {j : Fin m} (hj : ¬ Reads i e c (I j)) :
    iteratedFDeriv ℝ m (angle q ∘ meanMap i e c) w (fun j => Pi.single (I j) (v j)) = 0 := by
  classical
  rw [block_project i e c hq hw]
  refine (iteratedFDeriv ℝ m _ _).map_coord_zero j (funext fun k => ?_)
  rw [readProj_apply]
  split_ifs with hk
  · exact Pi.single_eq_of_ne (fun h : k = I j => hj (h ▸ hk)) _
  · rfl

/-- The block jets depend only on the spins which are read. -/
theorem block_congr {q : ℝ → ℝ} (hq : ContDiff ℝ (↑(⊤ : ℕ∞)) q) {w w' : ι → Amb n}
    (hw : w ∈ meanDomain i e c) (hw' : w' ∈ meanDomain i e c)
    (h : ∀ k, Reads i e c k → w k = w' k) (m : ℕ) (d : Fin m → ι → Amb n) :
    iteratedFDeriv ℝ m (angle q ∘ meanMap i e c) w d =
      iteratedFDeriv ℝ m (angle q ∘ meanMap i e c) w' d := by
  classical
  have he : readProj i e c w = readProj i e c w' := by
    funext k
    rw [readProj_apply, readProj_apply]
    split_ifs with hk
    · exact h k hk
    · rfl
  rw [block_project i e c hq hw, block_project i e c hq hw', he]

end Mean

/-- One bound for the jets of the mean map at unit spins. -/
theorem meanMap_jets (n : ℕ) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ {ι X : Type} [Fintype ι] [Fintype X] (i : ι) (e : X → ι) (c : X → ℝ),
      (∀ x, 0 ≤ c x) → ∑ x, c x = 1 → ∀ w : ι → Amb n, (∀ k, ‖w k‖ = 1) →
      JetAt 9 (meanMap i e c) w A := by
  obtain ⟨H, hH, hhat⟩ := hat_jets n
  have hfac : (1 : ℝ) ≤ (Nat.factorial 9 : ℕ) := by exact_mod_cast Nat.factorial_pos 9
  have hA : 1 ≤ (Nat.factorial 9 : ℕ) * H := one_le_mul_of_one_le_of_one_le hfac hH
  refine ⟨_, hA, fun {ι X} _ _ i e c hc hs w hw => ?_⟩
  have hwn : ‖w‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun k => (hw k).le
  have hev (k : ι) : JetAt 9 (fun w : ι → Amb n => w k) w 1 := by
    have hL : ‖(ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => Amb n) k)‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => by
        simpa using norm_le_pi_norm z k
    refine (JetAt.linear (r := 9)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => Amb n) k) w).mono ?_
    exact (mul_le_mul hL (max_le le_rfl hwn) (by positivity) zero_le_one).trans_eq (one_mul _)
  have hsum : JetAt 9 (fun w : ι → Amb n => ∑ x, c x • hat (w (e x))) w
      (∑ x, c x * ((Nat.factorial 9 : ℕ) * H)) := by
    refine JetAt.sum Finset.univ fun x _ => ?_
    have h1 : JetAt 9 (fun w : ι → Amb n => hat (w (e x))) w ((Nat.factorial 9 : ℕ) * H) := by
      refine ((hev (e x)).comp (hhat _ (hw (e x)))).mono (le_of_eq ?_)
      rw [max_self, one_pow, mul_one]
    have h2 := h1.smul (c x)
    rwa [Real.norm_of_nonneg (hc x)] at h2
  rw [← Finset.sum_mul, hs, one_mul] at hsum
  exact ((hev i).pair hsum).mono (max_le hA le_rfl)

/-! ### The penalty as a function of the half square of the chord -/

/-- The penalty profile: `B s t = profile s (t ^ 2 / 2)`. -/
@[expose] noncomputable def profile (t : Tests) (s u : ℝ) : ℝ :=
  ∫ v in (0 : ℝ)..u, growth (fun v => 1 - t.penProfile.f v) (v / s) - 1

theorem B_eq_profile (t : Tests) (s r : ℝ) : t.B s r = profile t s (r ^ 2 / 2) := rfl

theorem profile_contDiff (t : Tests) (s : ℝ) : ContDiff ℝ (↑(⊤ : ℕ∞)) (profile t s) :=
  smooth_interval_primitive
    (((growth_smooth t.penProfile).comp (contDiff_id.div_const s)).sub contDiff_const) 0

/-- Half the square of the chord between unit vectors. -/
theorem half_sq_chord {a b : Amb n} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) :
    ‖a - b‖ ^ 2 / 2 = 1 - inner ℝ a b := by
  rw [norm_sub_sq_real, ha, hb]
  ring

end SigmaModel.CompactHistoryInput
