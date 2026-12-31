module

public import YMFlow.M2.Statements.Main

/-!
# x.normalising: the normalising pair is the pair of the formulas (e.normalising)

Paper 05:186-190. At every exit data above the floor of Theorems B, C and x.fvariance, a pair
`(cs, cs')` with `IsNormalisingTh` and the pair `(c, c')` of the formulas (which is normalising by
Theorem C) give `1/g_m` within `O_m(β⁻²)` of the same expansion; their difference is
`(cs_m - c_m) + (cs'_m - c'_m)/X` with `X = σ_m cgm_{*,m}^{1/2} = ā_m + O(1) = β + O_m(1)`
((e.responsevalue) of x.fvariance and Theorem B), so both differences vanish (`uniq_of`).
-/

public section

namespace YMFlow.M2.Proofs.Normalising

open YMFlow

/-! ## Real lemmas -/

/-- If `|x| β ≤ K` for arbitrarily large `β`, then `x = 0`. -/
private theorem eq_zero_of_mul_le {x K : ℝ} (h : ∀ T : ℝ, ∃ β : ℝ, T ≤ β ∧ |x| * β ≤ K) :
    x = 0 := by
  by_contra hx
  have hx' : 0 < |x| := abs_pos.mpr hx
  obtain ⟨β, hT, hb⟩ := h ((|K| + 1) / |x|)
  rw [div_le_iff₀ hx'] at hT
  have := le_abs_self K
  nlinarith

/-- The uniqueness at one level (05:190): if for arbitrarily large `β` there is `X > 0` with
`|X - β| ≤ A` and `|d + d'/X| ≤ B β⁻²`, then `d = d' = 0`. -/
private theorem uniq_of {d d' A B : ℝ}
    (h : ∀ T : ℝ, ∃ β X : ℝ, T ≤ β ∧ 0 < X ∧ |X - β| ≤ A ∧ |d + d' / X| ≤ B * β ^ (-2 : ℤ)) :
    d = 0 ∧ d' = 0 := by
  -- for large `β`: `1 ≤ β`, `β ≤ 2X`, `X ≤ 2β`, and the bound multiplied out
  have key : ∀ T : ℝ, ∃ β X : ℝ, T ≤ β ∧ 1 ≤ β ∧ β ≤ 2 * X ∧ X ≤ 2 * β ∧ 0 < X ∧
      |d * X + d'| * β ^ 2 ≤ B * X := by
    intro T
    obtain ⟨β, X, hT, hX, hA, hb⟩ := h (max T (max 1 (2 * A)))
    have hT' := le_trans (le_max_left _ _) hT
    have h1 : 1 ≤ β := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hT
    have h2A : 2 * A ≤ β := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hT
    have hA' := abs_le.mp hA
    have hβ : 0 < β := by linarith
    have heq : d + d' / X = (d * X + d') / X := by field_simp
    rw [heq, abs_div, abs_of_pos hX, div_le_iff₀ hX, zpow_neg, zpow_two] at hb
    have hβ2 : 0 < β * β := mul_pos hβ hβ
    refine ⟨β, X, hT', h1, by linarith, by linarith, hX, ?_⟩
    have : |d * X + d'| * (β * β) ≤ B * (β * β)⁻¹ * X * (β * β) :=
      mul_le_mul_of_nonneg_right hb hβ2.le
    rw [show B * (β * β)⁻¹ * X * (β * β) = B * X by field_simp] at this
    nlinarith
  have hd : d = 0 := by
    refine eq_zero_of_mul_le (K := 4 * |B| + 2 * |d'|) fun T => ?_
    obtain ⟨β, X, hT, h1, h2, h3, hX, hb⟩ := key T
    refine ⟨β, hT, ?_⟩
    -- `|d| X ≤ |dX + d'| + |d'|`, so `|d| X β² ≤ B X + |d'| β²`
    have htri : |d| * X ≤ |d * X + d'| + |d'| := by
      have := abs_sub_abs_le_abs_sub (d * X) (-d')
      rw [abs_neg, sub_neg_eq_add, abs_mul, abs_of_pos hX] at this
      linarith
    have hβ : 0 < β := by linarith
    have hβ2 : 0 < β ^ 2 := by positivity
    have h4 : |d| * X * β ^ 2 ≤ B * X + |d'| * β ^ 2 := by
      have := mul_le_mul_of_nonneg_right htri hβ2.le
      nlinarith
    -- `B X ≤ 2|B| β ≤ 2|B| β²` and `|d| β ≤ 2 |d| X`
    have hBX : B * X ≤ 2 * |B| * β ^ 2 := by
      have e1 : B * X ≤ |B| * (2 * β) :=
        (mul_le_mul_of_nonneg_right (le_abs_self B) hX.le).trans
          (mul_le_mul_of_nonneg_left h3 (abs_nonneg B))
      have e2 : |B| * β ≤ |B| * β ^ 2 :=
        mul_le_mul_of_nonneg_left (by nlinarith) (abs_nonneg B)
      linarith
    have hdb : |d| * β * β ^ 2 ≤ 2 * (|d| * X * β ^ 2) := by
      have := mul_le_mul_of_nonneg_left h2 (abs_nonneg d)
      nlinarith
    have : |d| * β * β ^ 2 ≤ (4 * |B| + 2 * |d'|) * β ^ 2 := by nlinarith
    exact le_of_mul_le_mul_right this hβ2
  refine ⟨hd, ?_⟩
  refine eq_zero_of_mul_le (K := 4 * |B|) fun T => ?_
  obtain ⟨β, X, hT, h1, h2, h3, hX, hb⟩ := key T
  refine ⟨β, hT, ?_⟩
  rw [hd, zero_mul, zero_add] at hb
  have hB : B * X ≤ |B| * (2 * β) :=
    (mul_le_mul_of_nonneg_right (le_abs_self B) hX.le).trans
      (mul_le_mul_of_nonneg_left h3 (abs_nonneg B))
  have hβ : 0 < β := by linarith
  nlinarith [abs_nonneg B, abs_nonneg d']

/-! ## The numbers `ā_k` of Theorem B -/

/-- A sequence decreasing on `[0, M]` with `3 ≤ f M` and steps at most `D` (where `f ≥ 3`) satisfies
`3 ≤ f k ≤ f 0` and `f 0 - k D ≤ f k` for `k ≤ M`. -/
private theorem seq_bounds {f : ℕ → ℝ} {M : ℕ} {D : ℝ}
    (hdec : ∀ k < M, f (k + 1) < f k) (h3 : 3 ≤ f M)
    (hstep : ∀ k < M, 3 ≤ f k → |f (k + 1) - f k| ≤ D) :
    ∀ k ≤ M, 3 ≤ f k ∧ f k ≤ f 0 ∧ f 0 - k * D ≤ f k := by
  have hge : ∀ i k, k + i = M → f M ≤ f k := by
    intro i
    induction i with
    | zero => intro k hk; simp only [add_zero] at hk; rw [hk]
    | succ i ih =>
      intro k hk
      have h1 := ih (k + 1) (by omega)
      have h2 := hdec k (by omega)
      linarith
  have h3k : ∀ k ≤ M, 3 ≤ f k := fun k hk => h3.trans (hge (M - k) k (by omega))
  intro k hk
  refine ⟨h3k k hk, ?_⟩
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨ih1, ih2⟩ := ih (by omega)
    have hd := hdec k (by omega)
    have hs := abs_le.mp (hstep k (by omega) (h3k k (by omega)))
    push_cast
    constructor <;> linarith

/-- The step bound of the recursion of Theorem B where `ā ≥ 3`. -/
private theorem step_le {x y κl t CB e : ℝ} (hκ : 0 ≤ κl) (hCB : 0 < CB) (hx : 3 ≤ x)
    (he : e ≤ 1) (h : |y - x + κl + t / x| ≤ CB * (x ^ (-2 : ℤ) + e)) :
    |y - x| ≤ κl + |t| / 3 + CB * (1 / 9 + 1) := by
  have hx0 : 0 < x := by linarith
  have ht : |t / x| ≤ |t| / 3 := by
    rw [abs_div, abs_of_pos hx0]
    exact div_le_div_of_nonneg_left (abs_nonneg t) (by norm_num) hx
  have hx2 : x ^ (-2 : ℤ) ≤ 1 / 9 := by
    rw [zpow_neg, zpow_two]
    rw [inv_le_comm₀ (by positivity) (by norm_num)]
    norm_num
    nlinarith
  have hCBb : CB * (x ^ (-2 : ℤ) + e) ≤ CB * (1 / 9 + 1) :=
    mul_le_mul_of_nonneg_left (by linarith) hCB.le
  have h1 := abs_le.mp h
  have h2 := abs_le.mp ht
  rw [abs_le]
  constructor <;> linarith

/-! ## Exit flows exist -/

/-- At exit data, for `β ≥ β̄` there are an exit level `M` and an exit flow (by `Flow.exists_flow`, with
`L' = L₀ b^j b^M`). -/
private theorem exists_exitFlow {N : ℕ} {ε : ℝ} (K : Construction N ε) {θ δ : ℝ} {j : ℕ}
    {βbar : ℝ} (hS : K.ExitSettingTh θ δ j βbar) {β : ℝ} (hβ : βbar ≤ β) :
    ∃ M : ℕ, K.IsExitLevelTh θ δ β M ∧ ∃ F : Flow K, F.IsExitFlowTh θ j β M := by
  obtain ⟨M, hM, hlt, -, hlo, hhi⟩ := hS.2.2 β hβ
  have hdvd : K.L₀ ∣ ((K.sideA j M : ℕ+) : ℕ) :=
    show K.L₀ ∣ K.L₀ * K.b ^ j * K.b ^ M from Dvd.intro (K.b ^ j * K.b ^ M) (by ring)
  obtain ⟨F, hFn, hFL, hF0⟩ :=
    Flow.exists_flow K (K.exitStepsTh θ β) (by omega) (K.sideA j M) hdvd β hlo hhi
  refine ⟨M, hM, F, hFn, hF0, ?_⟩
  show ((K.sideA j M : ℕ+) : ℕ) ∣ K.b ^ (F.n - 0) * (F.L' : ℕ)
  rw [hFL]
  exact Dvd.intro_left _ rfl

/-! ## One level -/

/-- The uniqueness at the level `m` (05:186-190), at exit data where Theorem B and (e.responsevalue) hold,
for two normalising pairs. -/
private theorem eq_at {N : ℕ} {ε : ℝ} (K : Construction N ε) {θ δ : ℝ} {j : ℕ} {βbar : ℝ}
    {cs cs' c c' : ℕ → ℝ} (hS : K.ExitSettingTh θ δ j βbar) (hB : K.MaxwellFlowAtTh θ δ j βbar)
    (hF : ∃ CF : ℝ, ∀ β : ℝ, βbar ≤ β → ∀ M : ℕ, K.IsExitLevelTh θ δ β M →
      ∀ Fl : Flow K, Fl.IsExitFlowTh θ j β M → ∀ m, m ≤ M → ∃ hm : Fl.Def m,
        |K.sigma m ^ 2 * (Fl.cgmStar m hm).toReal - Fl.abar m hm ^ 2| ≤ CF * Fl.abar m hm)
    (h1 : K.IsNormalisingTh θ δ j cs cs') (h2 : K.IsNormalisingTh θ δ j c c') (m : ℕ) :
    cs m = c m ∧ cs' m = c' m := by
  obtain ⟨-, c₀, CB, hc₀, hCB, hBm⟩ := hB
  obtain ⟨CF, hFv⟩ := hF
  obtain ⟨C1, β01, h1m⟩ := h1.2.2 m
  obtain ⟨C2, β02, h2m⟩ := h2.2.2 m
  have hκ : 0 ≤ kappa N * Real.log K.b := by
    have hb : (1 : ℝ) < K.b := by exact_mod_cast (show 1 < K.b by have := K.three_le_b; omega)
    exact mul_nonneg (by unfold kappa; positivity) (Real.log_pos hb).le
  set D : ℝ := kappa N * Real.log K.b + |θ * kappa N ^ 2 * Real.log K.b| / 3 + CB * (1 / 9 + 1)
    with hDdef
  have hD : 0 < D := by
    have := abs_nonneg (θ * kappa N ^ 2 * Real.log K.b)
    have : 0 < CB * (1 / 9 + 1) := by positivity
    rw [hDdef]; linarith
  suffices H : ∀ T : ℝ, ∃ β X : ℝ, T ≤ β ∧ 0 < X ∧ |X - β| ≤ |CF| + m * D ∧
      |(cs m - c m) + (cs' m - c' m) / X| ≤ (C1 + C2) * β ^ (-2 : ℤ) by
    obtain ⟨e1, e2⟩ := uniq_of H
    exact ⟨sub_eq_zero.mp e1, sub_eq_zero.mp e2⟩
  intro T
  set β : ℝ := max (max T βbar) (max (max β01 β02) (CB + (m + 1) * D)) with hβdef
  have hβT : T ≤ β := le_trans (le_max_left _ _) (le_max_left _ _)
  have hβb : βbar ≤ β := le_trans (le_max_right _ _) (le_max_left _ _)
  have hβ1 : β01 ≤ β := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_right _ _)
  have hβ2 : β02 ≤ β :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_right _ _)
  have hβC : CB + (m + 1) * D ≤ β := le_trans (le_max_right _ _) (le_max_right _ _)
  obtain ⟨M, hM, F, hFl⟩ := exists_exitFlow K hS hβb
  obtain ⟨hdef, -, h0, h3, hCBle, hrec⟩ := hBm β hβb M hM F hFl
  -- the numbers `ā_k`, `k ≤ M`, as a sequence
  set f : ℕ → ℝ := fun k => if h : k ≤ M then F.abar k (hdef k h) else 0 with hfdef
  have hfk : ∀ k (h : k ≤ M), f k = F.abar k (hdef k h) := fun k h => dif_pos h
  have hb := seq_bounds (f := f) (M := M) (D := D)
    (fun k hk => by rw [hfk k (by omega), hfk (k + 1) hk]; exact (hrec k hk).1)
    (by rw [hfk M le_rfl]; exact h3)
    (fun k hk h3k => by
      rw [hfk k hk.le, hfk (k + 1) hk] at *
      exact step_le hκ hCB h3k (Real.exp_le_one_iff.mpr (by
        have : (0 : ℝ) ≤ c₀ * k := by positivity
        linarith)) (hrec k hk).2)
  have hf0 : f 0 = β := by rw [hfk 0 (Nat.zero_le M)]; exact h0
  -- `M > m`: `β = ā_0 ≤ ā_M + M D ≤ C_B + M D`
  have hmM : m ≤ M := by
    obtain ⟨-, -, hlow⟩ := hb M le_rfl
    have hfM : f M ≤ CB := by rw [hfk M le_rfl]; exact hCBle
    have : ((m : ℝ) + 1) * D ≤ (M : ℝ) * D := by linarith
    have := le_of_mul_le_mul_right this hD
    have : (m : ℝ) < M := by linarith
    exact_mod_cast this.le
  obtain ⟨hf3, hfle, hflo⟩ := hb m hmM
  obtain ⟨hm, hfv⟩ := hFv β hβb M hM F hFl m hmM
  obtain ⟨hm1, ⟨-, hσ, hcg0, hcgT⟩, hb1⟩ := h1m β hβ1 M hM hmM F hFl
  obtain ⟨hm2, -, hb2⟩ := h2m β hβ2 M hM hmM F hFl
  have hfm : F.abar m hm = f m := (hfk m hmM).symm
  rw [hfm] at hfv
  set X : ℝ := K.sigma m * Real.sqrt (F.cgmStar m hm).toReal with hXdef
  have hcg : 0 < (F.cgmStar m hm).toReal := ENNReal.toReal_pos hcg0.ne' hcgT.ne
  have hX : 0 < X := mul_pos hσ (Real.sqrt_pos.2 hcg)
  have hX2 : X ^ 2 = K.sigma m ^ 2 * (F.cgmStar m hm).toReal := by
    rw [hXdef, mul_pow, Real.sq_sqrt hcg.le]
  rw [← hX2] at hfv
  -- `|X - ā_m| ≤ |C_F|`
  have hXf : |X - f m| ≤ |CF| := by
    have hpos : 0 < X + f m := by linarith
    have e : |X ^ 2 - f m ^ 2| = |X - f m| * (X + f m) := by
      rw [show X ^ 2 - f m ^ 2 = (X - f m) * (X + f m) by ring, abs_mul, abs_of_pos hpos]
    rw [e] at hfv
    have : CF * f m ≤ |CF| * (X + f m) := by
      have := le_abs_self CF
      have := abs_nonneg CF
      nlinarith
    exact le_of_mul_le_mul_right (hfv.trans this) hpos
  refine ⟨β, X, hβT, hX, ?_, ?_⟩
  · have e1 := abs_le.mp hXf
    rw [abs_le]
    constructor <;> nlinarith
  · have hdiff : F.gInv cs cs' m hm1 - F.gInv c c' m hm2 = (cs m - c m) + (cs' m - c' m) / X := by
      simp only [Flow.gInv, hXdef]
      ring
    rw [← hdiff]
    have e1 := abs_le.mp hb1
    have e2 := abs_le.mp hb2
    rw [abs_le, add_mul]
    constructor <;> linarith

/-! ## The statement -/

/-- **x.normalising** (05:186-190): above the floors of Theorem C (`PairPart`), Theorem B and
x.fvariance, every normalising pair at exit data is the pair of the formulas (e.normalising). -/
theorem proof : ∀ (N : ℕ) (ε : ℝ) (K : _root_.YMFlow.Construction N ε),
    (_root_.YMFlow.M2.TheoremC.Stmt N ε K) → (_root_.YMFlow.M2.GY.Stmt N ε K) →
    (_root_.YMFlow.M2.FVariance.Stmt N ε K) → (_root_.YMFlow.M2.TheoremB.Stmt N ε K) →
    (_root_.YMFlow.M2.Sigma.Stmt N ε K) → _root_.YMFlow.M2.Normalising.Stmt N ε K := by
  intro N ε K hC _ hFV hB _ θ hθ q Fd hq vbar hv Cx hCx
  obtain ⟨β₁C, hC1⟩ := hC.1 θ hθ q Fd hq vbar hv Cx hCx
  obtain ⟨β₁B, hB1⟩ := hB θ hθ Cx hCx
  obtain ⟨CF, β₁F, hF1⟩ := hFV.2 θ hθ Cx hCx
  refine ⟨max β₁C (max β₁B β₁F), fun βss hβss δ j βbar hE cs cs' hN => ?_⟩
  have hflow := hC1 βss (le_trans (le_max_left _ _) hβss) δ j βbar hE
  have hmax := hB1 βss (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hβss) δ j βbar hE
  have hfv := hF1 βss (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hβss) δ j βbar hE
  have key := fun m => eq_at K hE.1 hmax
    ⟨CF, fun β hβ M hM Fl hFl m hm => by
      obtain ⟨hm', -, -, -, -, -, -, -, -, hlast⟩ := hfv β hβ M hM Fl hFl m hm
      exact ⟨hm', hlast⟩⟩ hN hflow.2.1 m
  exact ⟨funext fun m => (key m).1, funext fun m => (key m).2⟩

end YMFlow.M2.Proofs.Normalising
