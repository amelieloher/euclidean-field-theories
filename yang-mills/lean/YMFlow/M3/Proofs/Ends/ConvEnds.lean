module

public import YMFlow.M3.Proofs.Ends.Pairs
public import YMFlow.Lib.Ward.RV10
public import YMFlow.Lib.Ward.XQ1

/-!
# l.ends, helper: the sums of `𝒱_R(0)` and `𝒱_R(1)` converge absolutely (B:302, B:553)

The tadpole of a pair on the joint space grows at most polynomially (`tadpole_joint_growth`), and `𝒢∘` decays exponentially, so the
sum `⟨𝔭,𝒢∘𝔭⟩` per coarse cell converges absolutely (`summable_gappedPair`). With `absConv_ends` this is the first half of l.ends.
-/

public section

noncomputable section

namespace YMFlow.M3.Proofs.Ends

open YMFlow YMFlow.M3 YMFlow.Lib.Ward

variable {N : ℕ} {ε c₀ c₁ : ℝ} {Cj₀ Cj₁ : ℕ → ℝ} {K : Construction N ε} {X : Lie N}

/-- The sites of the fine links, from those of the joint links. -/
theorem sok_fineLink {b : ℕ} (hb : 0 < b) : SOk (fineLinkSites b) :=
  ⟨fun u s => Sum.inl_injective ((sok_jointLink hb).neg u (.inl s)), fun u s => (sok_jointLink hb).pos u (.inl s)⟩

/-- A polynomial bound at one site times exponential decay in the distance to another site. -/
private theorem poly_exp {c : ℝ} (hc : 0 < c) (k : ℕ) (p : Dir → ℝ) : ∃ D : ℝ, 0 ≤ D ∧ ∀ x : Dir → ℝ,
    Real.exp (-(c * enorm4 (p - x))) * (1 + enorm4 x) ^ k ≤ D * Real.exp (-(c / 2 * enorm4 (x - p))) := by
  obtain ⟨A, hA0, hA⟩ := YMFlow.Lib.Series.one_add_pow_le_exp (half_pos hc) k
  have hp := YMFlow.Lib.Misc.enorm4_nonneg p
  refine ⟨(1 + enorm4 p) ^ k * A, by positivity, fun x => ?_⟩
  have hx := YMFlow.Lib.Misc.enorm4_nonneg x
  have hd := YMFlow.Lib.Misc.enorm4_nonneg (x - p)
  have h1 : enorm4 x ≤ enorm4 p + enorm4 (x - p) := by
    simpa using YMFlow.Lib.Taylor.enorm4_add_le p (x - p)
  have h2 : (1 + enorm4 x) ^ k ≤ (1 + enorm4 p) ^ k * (A * Real.exp (c / 2 * enorm4 (x - p))) :=
    calc (1 + enorm4 x) ^ k ≤ ((1 + enorm4 p) * (1 + enorm4 (x - p))) ^ k :=
          pow_le_pow_left₀ (by linarith) (by nlinarith [mul_nonneg hp hd]) k
      _ = (1 + enorm4 p) ^ k * (1 + enorm4 (x - p)) ^ k := mul_pow _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left (hA _ hd) (by positivity)
  have e1 : enorm4 (p - x) = enorm4 (x - p) := by rw [← YMFlow.Lib.Taylor.enorm4_neg, neg_sub]
  have e2 : Real.exp (-(c * enorm4 (x - p))) * Real.exp (c / 2 * enorm4 (x - p)) = Real.exp (-(c / 2 * enorm4 (x - p))) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [e1, ← e2]
  calc _ ≤ Real.exp (-(c * enorm4 (x - p))) * ((1 + enorm4 p) ^ k * (A * Real.exp (c / 2 * enorm4 (x - p)))) :=
        mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
    _ = _ := by ring

/-- `Σ ⟨f,𝒢g⟩` over one cell converges absolutely for `𝒢` with exponential decay and `f`, `g` of polynomial growth. -/
theorem summable_gappedPair (hb : 0 < K.b) {Go : TKer N (Link ℤ) (Link ℤ)}
    (hGo : Go.ExpDecay X (fineLinkSites K.b) (fineLinkSites K.b)) {p : JLab N → Fin 3 → ℝ}
    (hp : ∃ C : ℝ, 0 ≤ C ∧ ∃ k : ℕ, ∀ (i : JLab N) (n : Fin 3), |p i n| ≤ C * (1 + enorm4 ((jointLinkSites K.b).pos i.1)) ^ k)
    (n : Fin 3) :
    Summable fun q : (((Dir → Fin K.b) × Dir) × LieIdx N) × FLab N =>
      |coefProd ![fun m => p ((Sum.inl (fineCellLab K.b q.1).1, (fineCellLab K.b q.1).2)) m,
        fun m => Go m (fineCellLab K.b q.1).1 q.2.1 (fineCellLab K.b q.1).2 q.2.2, fun m => p (Sum.inl q.2.1, q.2.2) m] n| := by
  obtain ⟨C, hC, k, hCp⟩ := hp
  obtain ⟨c, hc, B, hB, hBG⟩ := n3_kernel_le (ι := Unit) (F := fun _ => Go) (by
    obtain ⟨C, c, hc, h⟩ := hGo; exact ⟨C, c, hc, fun _ => h⟩)
  refine (summable_prod_of_nonneg fun _ => abs_nonneg _).2 ⟨fun a => ?_, (hasSum_fintype _).summable⟩
  set e₀ := fineCellLab K.b a
  set x₀ := (fineLinkSites K.b).pos e₀.1
  obtain ⟨D, hD, hDx⟩ := poly_exp hc k x₀
  have hsum : Summable fun q : FLab N => Real.exp (-(c / 2 * enorm4 ((fineLinkSites K.b).pos q.1 - x₀))) :=
    (summable_prod_of_nonneg fun _ => (Real.exp_pos _).le).2 ⟨fun e => (hasSum_fintype _).summable, by
      simpa using (summable_sites (sok_fineLink hb) (YMFlow.Lib.Ward.finCell_fineLink hb) (half_pos hc) x₀).mul_left _⟩
  refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun q => ?_)
    (hsum.mul_left (n3 (T3.mk (p (.inl e₀.1, e₀.2))) * (B * (1 + enorm4 x₀) ^ 2) * (3 * C * D)))
  have h1 : n3 (T3.mk (p (.inl q.1, q.2))) ≤ 3 * (C * (1 + enorm4 ((fineLinkSites K.b).pos q.1)) ^ k) :=
    n3_le_of _ _ fun m => hCp (.inl q.1, q.2) m
  have h2 := hBG () e₀.1 q.1 e₀.2 q.2 x₀ (.inl rfl)
  have h3 := hDx ((fineLinkSites K.b).pos q.1)
  have e0 := YMFlow.Lib.Misc.enorm4_nonneg x₀
  rw [T3.coefProd_three]
  refine (abs_le_n3 _ n).trans ((n3_mul_le _ _).trans ?_)
  calc _ ≤ (n3 (T3.mk (p (.inl e₀.1, e₀.2))) * (B * (1 + enorm4 x₀) ^ 2 *
          Real.exp (-(c * enorm4 (x₀ - (fineLinkSites K.b).pos q.1))))) *
          (3 * (C * (1 + enorm4 ((fineLinkSites K.b).pos q.1)) ^ k)) :=
        mul_le_mul ((n3_mul_le _ _).trans (mul_le_mul_of_nonneg_left h2 (n3_nonneg _))) h1 (n3_nonneg _)
          (mul_nonneg (n3_nonneg _) (by positivity))
    _ = n3 (T3.mk (p (.inl e₀.1, e₀.2))) * (B * (1 + enorm4 x₀) ^ 2) * (3 * C) *
          (Real.exp (-(c * enorm4 (x₀ - (fineLinkSites K.b).pos q.1))) * (1 + enorm4 ((fineLinkSites K.b).pos q.1)) ^ k) := by ring
    _ ≤ n3 (T3.mk (p (.inl e₀.1, e₀.2))) * (B * (1 + enorm4 x₀) ^ 2) * (3 * C) *
          (D * Real.exp (-(c / 2 * enorm4 ((fineLinkSites K.b).pos q.1 - x₀)))) :=
        mul_le_mul_of_nonneg_left h3 (mul_nonneg (mul_nonneg (n3_nonneg _) (by positivity)) (by positivity))
    _ = _ := by ring

/-- **The sums of `𝒱_R(0)` and `𝒱_R(1)` converge absolutely.** -/
theorem calVAbsConv_ends (hW : Ward.Stmt N ε K) (hJ : Joint.Stmt N ε K) {q : ℕ} (hq : 2 ≤ q) (Fd : M2.PertFlow K q)
    {χ : ℝ → ℝ} (hχ : IsCutoff χ) (J : JointData N) {X : Lie N} (hX : ‖X‖ = 1) (hV : J.Valid K (Fd.Winf 0) X)
    (H : HaarChart N) {R : ℝ} (hR : 2 ≤ R) :
    J.CalVAbsConv K (Fd.Winf 0) X (Fd.Winf 1) H χ R 0 ∧ J.CalVAbsConv K (Fd.Winf 0) X (Fd.Winf 1) H χ R 1 := by
  have hb := YMFlow.Lib.Misc.K_b_pos K
  have hA := absConv_ends hW hJ hq Fd hχ J hX hV H hR
  obtain ⟨cg, -, h⟩ := hJ q hq Fd
  have h8 := (h X hX).2.2.2.2.2.2.2 J hV R hR
  have hm := h8.2.2.2.2.2.2.2.2.1
  have hp := h8.2.2.2.2.2.2.2.2.2
  have hGo := hV.2.2.1.2.1
  refine ⟨⟨hA.1, fun n => ?_⟩, ⟨hA.2, fun n => ?_⟩⟩
  · rw [pairTheta_zero]
    exact summable_gappedPair hb hGo (tadpole_joint_growth K X (Fd.Winf 0) (Fd.Winf 1) H hm.2.1 hm.2.2.1 hm.2.2.2.2.1
      hm.2.2.2.2.2.1 hm.2.2.2.2.2.2.1 hm.2.2.2.2.2.2.2.2.1) n
  · rw [pairTheta_one]
    exact summable_gappedPair hb hGo (tadpole_joint_growth K X (Fd.Winf 0) (Fd.Winf 1) H hp.2.1 hp.2.2.1 hp.2.2.2.2.1
      hp.2.2.2.2.2.1 hp.2.2.2.2.2.2.1 hp.2.2.2.2.2.2.2.2.1) n

end YMFlow.M3.Proofs.Ends
