module

public import YMFlow.M3.Proofs.Joint.Gal1
public import YMFlow.Lib.Resolvent.RX1
public import YMFlow.Lib.Graphs.PD1
public import YMFlow.Lib.SUChart.PJ3
public import YMFlow.Lib.Misc.Misc24
public import YMFlow.Lib.Ward.RL1
public import YMFlow.Lib.Misc.RL2

/-!
# x.joint, helper: `t`-kernels on cells as kernels on links

The `t`-kernels of Section 11 have their coordinates in a coarse point and a cell (`CellIdx`). `Rep b b' F O`: the kernel `F`
on links has the entries of `O`. Products correspond (`Rep.mul`), and a `t`-kernel with the bounds of 11:104 gives a local
kernel (`Rep.loc`).
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.Joint

open YMFlow YMFlow.Lib.Ward YMFlow.Lib.Misc YMFlow.Lib.SUChart YMFlow.Lib.Graphs

variable {N : ℕ}

/-- The kernel `F` on links has the entries of the `t`-kernel `O` on cells. -/
def Rep (b b' : ℕ) (F : TKer N (Link ℤ) (Link ℤ)) (O : TKernel (CellIdx b N) (CellIdx b' N)) : Prop :=
  ∀ n y y' (a : CellIdx b N) (a' : CellIdx b' N), F n (a.link y) (a'.link y') a.2.2 a'.2.2 = O n y y' a a'

/-- The kernel on links of a `t`-kernel on cells. -/
def ofCell (b b' : ℕ) (hb : 0 < b) (hb' : 0 < b') (O : TKernel (CellIdx b N) (CellIdx b' N)) :
    TKer N (Link ℤ) (Link ℤ) := fun n e e' α β =>
  O n (M2.cellZ b e.1) (M2.cellZ b' e'.1) (YMFlow.Lib.Graphs.cellOff b hb e.1, e.2, α) (YMFlow.Lib.Graphs.cellOff b' hb' e'.1, e'.2, β)

theorem rep_ofCell {b b' : ℕ} (hb : 0 < b) (hb' : 0 < b') (O : TKernel (CellIdx b N) (CellIdx b' N)) :
    Rep b b' (ofCell b b' hb hb' O) O := fun n y y' a a' => by
  unfold ofCell
  rw [cellZ_link b hb, cellZ_link b' hb', cellOff_link b hb, cellOff_link b' hb']
  rfl

variable {b b' b'' : ℕ} {F : TKer N (Link ℤ) (Link ℤ)} {O : TKernel (CellIdx b N) (CellIdx b' N)}

theorem Rep.entry (hb : 0 < b) (hb' : 0 < b') (h : Rep b b' F O) (n : Fin 3) (e e' : Link ℤ) (α β : LieIdx N) :
    F n e e' α β = O n (M2.cellZ b e.1) (M2.cellZ b' e'.1) (YMFlow.Lib.Graphs.cellOff b hb e.1, e.2, α) (YMFlow.Lib.Graphs.cellOff b' hb' e'.1, e'.2, β) := by
  have := h n (M2.cellZ b e.1) (M2.cellZ b' e'.1) (YMFlow.Lib.Graphs.cellOff b hb e.1, e.2, α) (YMFlow.Lib.Graphs.cellOff b' hb' e'.1, e'.2, β)
  rwa [YMFlow.Lib.Graphs.link_cell b hb, YMFlow.Lib.Graphs.link_cell b' hb'] at this

theorem Rep.unique (hb : 0 < b) (hb' : 0 < b') {F' : TKer N (Link ℤ) (Link ℤ)} (h : Rep b b' F O)
    (h' : Rep b b' F' O) : F = F' := by
  funext n e e'
  ext α β
  rw [h.entry hb hb', h'.entry hb hb']

theorem Rep.adj (h : Rep b b' F O) : Rep b' b F.adj O.adj := fun n y y' a a' => h n y' y a' a

theorem Rep.add {F' : TKer N (Link ℤ) (Link ℤ)} {O' : TKernel (CellIdx b N) (CellIdx b' N)} (h : Rep b b' F O)
    (h' : Rep b b' F' O') : Rep b b' (F + F') (O + O') := fun n y y' a a' =>
  congrArg₂ (· + ·) (h n y y' a a') (h' n y y' a a')

theorem Rep.sub {F' : TKer N (Link ℤ) (Link ℤ)} {O' : TKernel (CellIdx b N) (CellIdx b' N)} (h : Rep b b' F O)
    (h' : Rep b b' F' O') : Rep b b' (F - F') (O - O') := fun n y y' a a' =>
  congrArg₂ (· - ·) (h n y y' a a') (h' n y y' a a')

theorem rep_one (hb : 0 < b) : Rep b b (TKer.one : TKer N (Link ℤ) (Link ℤ)) TKernel.one := fun n y y' a a' => by
  unfold TKer.one TKernel.one
  by_cases h : n = 0 ∧ y = y'
  · obtain ⟨rfl, rfl⟩ := h
    by_cases ha : a = a'
    · subst ha; simp
    · by_cases hl : a.link y = a'.link y
      · have h1 : a.1 = a'.1 := by rw [← cellOff_link b hb y a, ← cellOff_link b hb y a', hl]
        have h2 : a.2.1 = a'.2.1 := congrArg Prod.snd hl
        have h3 : a.2.2 ≠ a'.2.2 := fun h3 => ha (Prod.ext h1 (Prod.ext h2 h3))
        rw [if_pos ⟨rfl, hl⟩, if_pos ⟨rfl, rfl⟩, Matrix.one_apply_ne h3, Matrix.one_apply_ne ha]
      · rw [if_neg fun h => hl h.2, if_pos ⟨rfl, rfl⟩, Matrix.one_apply_ne ha]
        rfl
  · rw [if_neg h, if_neg fun h' => h ⟨h'.1, ?_⟩]
    · rfl
    · rw [← cellZ_link b hb y a, h'.2, cellZ_link b hb]

/-! ## Products -/

theorem summable_entries {ι : Type} {κ μ : Type} [Fintype κ] {A : KernelM ι κ} {B : KernelM κ μ} (hA : KB A.toC)
    (hB : KB B.toC) (y y' : Pt ℤ) (i : ι) (j : κ) (k : μ) : Summable fun z => A y z i j * B z y' j k := by
  have h := comp_summable_norm hA hB y y' i j k
  refine Summable.of_norm (h.congr fun z => ?_)
  simp only [KernelM.toC, Matrix.map_apply, norm_mul, Complex.norm_real]

theorem rep_mul_aux (hb' : 0 < b') {G : TKer N (Link ℤ) (Link ℤ)} {O' : TKernel (CellIdx b' N) (CellIdx b'' N)}
    (h : Rep b b' F O) (h' : Rep b' b'' G O') (hO : KBt O.toC) (hO' : KBt O'.toC) (n m : Fin 3) (y y' : Pt ℤ)
    (a : CellIdx b N) (a' : CellIdx b'' N) :
    (Summable fun e => F n (a.link y) e * G m e (a'.link y')) ∧
      (∑' e, F n (a.link y) e * G m e (a'.link y')) a.2.2 a'.2.2 = (O n).comp (O' m) y y' a a' := by
  have hg : ∀ (l : LieIdx N) (p : (Dir → Fin b') × Dir) (α β : LieIdx N),
      Summable fun z => F n (a.link y) (linkE b' hb' (z, p)) α l * G m (linkE b' hb' (z, p)) (a'.link y') l β := by
    intro l p α β
    refine (summable_entries (hO n) (hO' m) y y' (a.1, a.2.1, α) (p.1, p.2, l) (a'.1, a'.2.1, β)).congr fun z => ?_
    rw [← h n y z (a.1, a.2.1, α) (p.1, p.2, l), ← h' m z y' (p.1, p.2, l) (a'.1, a'.2.1, β)]
    rfl
  have hs : Summable fun e => F n (a.link y) e * G m e (a'.link y') := YMFlow.Lib.Resolvent.summable_of_entries fun α β => by
    simp only [Matrix.mul_apply]
    exact summable_sum fun l _ => summable_link b' hb' _ fun p => hg l p α β
  refine ⟨hs, ?_⟩
  rw [YMFlow.Lib.Misc.mat_tsum_apply_real hs, YMFlow.Lib.SUChart.comp_apply _ _ _ _ (fun i j k => summable_entries (hO n) (hO' m) y y' i j k)]
  simp only [← h n y _ a _, ← h' m _ y' _ a']
  rw [tsum_congr fun z => sum_cell_one b' hb' z fun e l => F n (a.link y) e a.2.2 l * G m e (a'.link y') l a'.2.2,
    tsum_link b' hb' (fun e => ∑ l, F n (a.link y) e a.2.2 l * G m e (a'.link y') l a'.2.2)
      fun p => summable_sum fun l _ => hg l p _ _]
  rfl

/-- **Products correspond.** -/
theorem Rep.mul (hb' : 0 < b') {G : TKer N (Link ℤ) (Link ℤ)} {O' : TKernel (CellIdx b' N) (CellIdx b'' N)}
    (h : Rep b b' F O) (h' : Rep b' b'' G O') (hO : KBt O.toC) (hO' : KBt O'.toC) :
    Rep b b'' (F.mul G) (O.mul O') := fun n y y' a a' => by
  unfold TKer.mul TKernel.mul
  simp only [Matrix.sum_apply]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  split_ifs
  · exact (rep_mul_aux hb' h h' hO hO' i j y y' a a').2
  · rfl

/-! ## Locality -/

theorem ll_of_bound {α β : Type} {w : α → ℝ} {v : β → ℝ} (hw : ∀ a, 1 ≤ w a) (hv : ∀ b, 1 ≤ v b) {D : α → β → ℝ}
    (hD : ∀ a b, 0 ≤ D a b) {A : α → β → T3} {C c κ : ℝ} {p : ℕ} (hC : 0 ≤ C) (hc : 0 < c) (hκ : 0 ≤ κ)
    (h : ∀ a b, n3 (A a b) ≤ C * w a ^ p * Real.exp (-(c * D a b)))
    (h1 : ∀ a b, w a ≤ κ * v b * (1 + D a b)) (h2 : ∀ a b, v b ≤ κ * w a * (1 + D a b)) : LL w v A := by
  set M : ℕ → ℝ := fun q => (q.factorial / c ^ q) * Real.exp c
  have hM : ∀ q, 0 ≤ M q := fun q => by positivity
  have hE : ∀ q a b, (1 + D a b) ^ q * Real.exp (-(c * D a b)) ≤ M q := fun q a b =>
    YMFlow.Lib.Series.pow_mul_exp_le q c hc _ (hD a b)
  constructor
  · intro K
    refine ⟨p + K, C * κ ^ K * M K, by have := hM K; positivity, fun a b => ?_⟩
    have hwa : 0 ≤ w a := by linarith [hw a]
    have hvb : 0 ≤ v b := by linarith [hv b]
    have e1 := pow_le_pow_left₀ hvb (h2 a b) K
    calc n3 (A a b) * v b ^ K ≤ C * w a ^ p * Real.exp (-(c * D a b)) * (κ * w a * (1 + D a b)) ^ K :=
          mul_le_mul (h a b) e1 (by positivity) (by positivity)
      _ = C * κ ^ K * w a ^ (p + K) * ((1 + D a b) ^ K * Real.exp (-(c * D a b))) := by
          rw [mul_pow, mul_pow]; ring
      _ ≤ C * κ ^ K * w a ^ (p + K) * M K := mul_le_mul_of_nonneg_left (hE K a b) (by positivity)
      _ = _ := by ring
  · intro K
    refine ⟨p + K, C * κ ^ (p + K) * M (p + K), by have := hM (p + K); positivity, fun b a => ?_⟩
    have hwa : 0 ≤ w a := by linarith [hw a]
    have hvb : 0 ≤ v b := by linarith [hv b]
    have e1 := pow_le_pow_left₀ hwa (h1 a b) (p + K)
    calc n3 (A a b) * w a ^ K ≤ C * w a ^ p * Real.exp (-(c * D a b)) * w a ^ K :=
          mul_le_mul_of_nonneg_right (h a b) (by positivity)
      _ = C * Real.exp (-(c * D a b)) * w a ^ (p + K) := by ring
      _ ≤ C * Real.exp (-(c * D a b)) * (κ * v b * (1 + D a b)) ^ (p + K) :=
          mul_le_mul_of_nonneg_left e1 (by positivity)
      _ = C * κ ^ (p + K) * v b ^ (p + K) * ((1 + D a b) ^ (p + K) * Real.exp (-(c * D a b))) := by
          rw [mul_pow, mul_pow]; ring
      _ ≤ C * κ ^ (p + K) * v b ^ (p + K) * M (p + K) := mul_le_mul_of_nonneg_left (hE _ a b) (by positivity)
      _ = _ := by ring

/-- The position of a link and its cell. -/
theorem pos_cell (hb : 0 < b) (e : Link ℤ) : enorm4 ((b : ℝ)⁻¹ • midpt e - ptR (M2.cellZ b e.1)) ≤ 4 := by
  have hb' : (0 : ℤ) < b := by exact_mod_cast hb
  have hbr : (1 : ℝ) ≤ b := by exact_mod_cast hb
  refine (enorm4_le_of (s := 2) (by norm_num) fun i => ?_).trans (by norm_num)
  have e1 := Int.mul_ediv_add_emod (e.1 i) (b : ℤ)
  have e2 := Int.emod_nonneg (e.1 i) hb'.ne'
  have e3 := Int.emod_lt_of_pos (e.1 i) hb'
  have r1 : (b : ℝ) * ((e.1 i / (b : ℤ) : ℤ) : ℝ) + ((e.1 i % (b : ℤ) : ℤ) : ℝ) = e.1 i := by exact_mod_cast e1
  have r2 : (0 : ℝ) ≤ ((e.1 i % (b : ℤ) : ℤ) : ℝ) := by exact_mod_cast e2
  have r3 : ((e.1 i % (b : ℤ) : ℤ) : ℝ) ≤ b := by exact_mod_cast e3.le
  set s : ℝ := (1 / 2 : ℝ) * Pi.single (M := fun _ : Dir => ℝ) e.2 1 i
  have hs : 0 ≤ s ∧ s ≤ 1 := by
    simp only [s, Pi.single_apply]
    split_ifs <;> norm_num
  have hval : ((b : ℝ)⁻¹ • midpt e - ptR (M2.cellZ b e.1)) i = (b : ℝ)⁻¹ * (((e.1 i % (b : ℤ) : ℤ) : ℝ) + s) := by
    show (b : ℝ)⁻¹ * ((e.1 i : ℝ) + s) - ((e.1 i / (b : ℤ) : ℤ) : ℝ) = _
    rw [← r1]
    field_simp
    ring
  rw [hval, abs_of_nonneg (mul_nonneg (by positivity) (by linarith)), inv_mul_le_iff₀ (by linarith)]
  linarith

theorem cell_weight (hb : 0 < b) (p : Link ℤ × LieIdx N) :
    1 + (pdist (M2.cellZ b p.1.1) 0 : ℝ) ≤ 5 * wS (fineLinkSites b) p ∧
      wS (fineLinkSites b) p ≤ 5 * (1 + (pdist (M2.cellZ b p.1.1) 0 : ℝ)) := by
  set y := M2.cellZ b p.1.1
  set v : Dir → ℝ := (b : ℝ)⁻¹ • midpt p.1
  have h := pos_cell hb p.1
  have hw : wS (fineLinkSites b) p = 1 + enorm4 v := rfl
  have h1 : enorm4 v ≤ enorm4 (v - ptR y) + enorm4 (ptR y) := enorm4_le_add _ _
  have h2 : enorm4 (ptR y) ≤ enorm4 (v - ptR y) + enorm4 v := by
    have := enorm4_le_add (ptR y) v
    rwa [← neg_sub v (ptR y), YMFlow.Lib.Taylor.enorm4_neg] at this
  have h3 : (pdist y 0 : ℝ) ≤ enorm4 (ptR y) := by
    have := YMFlow.Lib.Ward.pdist_le_enorm4 y 0
    rwa [show ptR y - ptR 0 = ptR y from funext fun i => by simp [ptR]] at this
  have h4 : enorm4 (ptR y) ≤ 2 * (pdist y 0 : ℝ) := enorm4_le_of (Nat.cast_nonneg _) fun i => by
    have := YMFlow.Lib.Series.natAbs_le_pdist_Scaling y i
    have h5 : |((y i : ℤ) : ℝ)| = ((y i).natAbs : ℝ) := by rw [Nat.cast_natAbs, Int.cast_abs]
    show |((y i : ℤ) : ℝ)| ≤ _
    rw [h5]; exact_mod_cast this
  have h0 : 0 ≤ enorm4 v := enorm4_nonneg _
  have h0' : (0 : ℝ) ≤ pdist y 0 := Nat.cast_nonneg _
  rw [hw]
  constructor <;> linarith

theorem Rep.loc (hb : 0 < b) (hb' : 0 < b') (h : Rep b b' F O) (hO : KBt O.toC) :
    YMFlow.Lib.Resolvent.Loc (fineLinkSites b) (fineLinkSites b') F := by
  choose c C p hc hC hbd using hO
  obtain ⟨c₀, hc₀, hcle⟩ : ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ n, c₀ ≤ c n :=
    ⟨min (c 0) (min (c 1) (c 2)), lt_min (hc 0) (lt_min (hc 1) (hc 2)), fun n => by fin_cases n <;> simp⟩
  set P := p 0 + p 1 + p 2
  set C₀ := C 0 + C 1 + C 2
  have hC₀ : 0 ≤ C₀ := add_nonneg (add_nonneg (hC 0) (hC 1)) (hC 2)
  have hCle : ∀ n, C n ≤ C₀ := fun n => by
    have h0 := hC 0; have h1 := hC 1; have h2 := hC 2
    fin_cases n <;> simp [C₀] <;> linarith
  have hPle : ∀ n, p n ≤ P := fun n => by fin_cases n <;> simp [P] <;> omega
  refine ll_of_bound (D := fun q q' => (pdist (M2.cellZ b q.1.1) (M2.cellZ b' q'.1.1) : ℝ)) (C := 3 * (C₀ * 5 ^ P)) (c := c₀)
    (κ := 25) (p := P) (wS_one_le _) (wS_one_le _) (fun _ _ => Nat.cast_nonneg _) (by positivity) hc₀ (by norm_num)
    (fun q q' => ?_) (fun q q' => ?_) fun q q' => ?_
  · have hw := cell_weight hb q
    set d : ℝ := (pdist (M2.cellZ b q.1.1) (M2.cellZ b' q'.1.1) : ℝ)
    have hd : 0 ≤ d := Nat.cast_nonneg _
    have hx0 : (0 : ℝ) ≤ pdist (M2.cellZ b q.1.1) 0 := Nat.cast_nonneg _
    have hw0 := wS_one_le (fineLinkSites b) q
    have key : n3 (tl F.lab q q') ≤ 3 * (C₀ * (5 * wS (fineLinkSites b) q) ^ P * Real.exp (-(c₀ * d))) := by
      refine n3_le_of _ _ fun n => ?_
      rw [YMFlow.Lib.Resolvent.tl_lab_apply, h.entry hb hb']
      have h1 := hbd n (M2.cellZ b q.1.1) (M2.cellZ b' q'.1.1) (YMFlow.Lib.Graphs.cellOff b hb q.1.1, q.1.2, q.2)
        (YMFlow.Lib.Graphs.cellOff b' hb' q'.1.1, q'.1.2, q'.2)
      rw [TKernel.toC, KernelM.toC, Matrix.map_apply, Complex.norm_real, Real.norm_eq_abs] at h1
      refine h1.trans ?_
      refine mul_le_mul (mul_le_mul (hCle n) ?_ (by positivity) hC₀) ?_ (Real.exp_pos _).le (by positivity)
      · exact (pow_le_pow_right₀ (by linarith) (hPle n)).trans (pow_le_pow_left₀ (by linarith) hw.1 P)
      · exact Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right (hcle n) hd))
    refine key.trans (le_of_eq ?_)
    rw [mul_pow]; ring
  · have hw := cell_weight hb q
    have hw' := cell_weight hb' q'
    have h1 := YMFlow.Lib.Series.pdist_le_add (M2.cellZ b q.1.1) (M2.cellZ b' q'.1.1)
    have hd : (0 : ℝ) ≤ pdist (M2.cellZ b q.1.1) (M2.cellZ b' q'.1.1) := Nat.cast_nonneg _
    have hy : (0 : ℝ) ≤ pdist (M2.cellZ b' q'.1.1) 0 := Nat.cast_nonneg _
    nlinarith [mul_nonneg hd hy, mul_le_mul_of_nonneg_right hw'.1 (by linarith : (0 : ℝ) ≤ 1 + pdist (M2.cellZ b q.1.1) (M2.cellZ b' q'.1.1))]
  · have hw := cell_weight hb q
    have hw' := cell_weight hb' q'
    have h1 := YMFlow.Lib.Series.pdist_le_add (M2.cellZ b' q'.1.1) (M2.cellZ b q.1.1)
    rw [YMFlow.Lib.LatticeSym.pdist_comm' (M2.cellZ b' q'.1.1) (M2.cellZ b q.1.1)] at h1
    have hd : (0 : ℝ) ≤ pdist (M2.cellZ b q.1.1) (M2.cellZ b' q'.1.1) := Nat.cast_nonneg _
    have hy : (0 : ℝ) ≤ pdist (M2.cellZ b q.1.1) 0 := Nat.cast_nonneg _
    nlinarith [mul_nonneg hd hy, mul_le_mul_of_nonneg_right hw.1 (by linarith : (0 : ℝ) ≤ 1 + pdist (M2.cellZ b q.1.1) (M2.cellZ b' q'.1.1))]

end YMFlow.M3.Proofs.Joint
