module

public import YMFlow.M3.Statements.Joint
public import YMFlow.M3.Proofs.Compare.Bdry
public import YMFlow.Lib.Resolvent.PK3
public import YMFlow.Lib.Ward.Ward05
public import YMFlow.Lib.Misc.Misc15

/-!
# l.compare, Step 3 (B:732): (e.var) for the cut variation `χ_Rℳ`

For `ℳ` from the fine points to the joint links with the symmetries of a pair and with coefficients in transport
frames bounded on balls, `χ_Rℳ` has the symmetries of a pair and decays faster than every power, so l.ward on the
joint space gives (e.var) for the gauge variation by `χ_Rℳ`: the two traces converge absolutely and the variation is
`⟨𝔭,𝔟(χ_Rℳ)⟩` per coarse cell. And `𝔟(χ_Rℳ) = 𝔟(ℳ)`, since `𝒟_k` reads `ℳ` only at displacements at most `1/2`.
-/

public section

noncomputable section

namespace YMFlow.M3.Proofs.Compare

open YMFlow YMFlow.M3

variable {N : ℕ}

/-- The displacement from an end point of a joint link to its midpoint has the coordinates at most `1/2`. -/
private theorem jEnd_esq {b : ℕ} (hb : b ≠ 0) {e : JLink} {x : Pt ℤ} (h : JEnd b e x) :
    esq ((finePtSites b).pos x - (jointLinkSites b).pos e) ≤ 1 := by
  have hb' : (1 : ℝ) ≤ b := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hb
  have hb0 : (0 : ℝ) < b := by linarith
  have hc : ∀ i, |((finePtSites b).pos x - (jointLinkSites b).pos e) i| ≤ 1 / 2 := by
    intro i
    have hδ : ∀ c : ℝ, 0 ≤ c → c ≤ 1 / 2 → |c * (Pi.single (M := fun _ : Dir => ℝ) (e.elim Prod.snd Prod.snd) 1 i)| ≤ 1 / 2 := by
      intro c hc0 hc1
      by_cases hi : i = e.elim Prod.snd Prod.snd
      · rw [hi, Pi.single_eq_same, mul_one, abs_of_nonneg hc0]; exact hc1
      · rw [Pi.single_eq_of_ne hi, mul_zero, abs_zero]; norm_num
    have hinv : (b : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hb'
    have hinv0 : 0 ≤ (b : ℝ)⁻¹ := inv_nonneg.2 hb0.le
    cases e with
    | inl f =>
      have hd : ((finePtSites b).pos x - (jointLinkSites b).pos (.inl f)) i =
          (b : ℝ)⁻¹ * (ptR x i - ptR f.1 i - (1 / 2) * Pi.single (M := fun _ : Dir => ℝ) f.2 1 i) := by
        simp only [finePtSites, jointLinkSites, fineLinkSites, Sum.elim_inl, Pi.sub_apply, Pi.smul_apply,
          smul_eq_mul, midpt, Pi.add_apply]
        ring
      rw [hd]
      rcases (show f.1 = x ∨ f.tgt = x from h) with h | h
      · subst h
        have := hδ ((b : ℝ)⁻¹ * (1 / 2)) (by positivity) (by nlinarith)
        rw [show (b : ℝ)⁻¹ * (ptR f.1 i - ptR f.1 i - 1 / 2 * Pi.single (M := fun _ : Dir => ℝ) f.2 1 i) =
          -((b : ℝ)⁻¹ * (1 / 2) * Pi.single (M := fun _ : Dir => ℝ) f.2 1 i) by ring, abs_neg]
        exact this
      · subst h
        have := hδ ((b : ℝ)⁻¹ * (1 / 2)) (by positivity) (by nlinarith)
        have e1 : ptR f.tgt i = ptR f.1 i + Pi.single (M := fun _ : Dir => ℝ) f.2 1 i := by
          by_cases hi : i = f.2
          · subst hi; simp [ptR, Link.tgt, unit]
          · simp [ptR, Link.tgt, unit, Pi.single_eq_of_ne hi]
        rw [e1, show (b : ℝ)⁻¹ * (ptR f.1 i + Pi.single (M := fun _ : Dir => ℝ) f.2 1 i - ptR f.1 i -
          1 / 2 * Pi.single (M := fun _ : Dir => ℝ) f.2 1 i) =
          (b : ℝ)⁻¹ * (1 / 2) * Pi.single (M := fun _ : Dir => ℝ) f.2 1 i by ring]
        exact this
    | inr f =>
      have hz : ∀ y : Pt ℤ, (b : ℝ)⁻¹ * ptR (coarseZ b y) i = ptR y i := by
        intro y
        simp only [ptR, coarseZ]
        push_cast
        field_simp
      have hd : ((finePtSites b).pos x - (jointLinkSites b).pos (.inr f)) i =
          (b : ℝ)⁻¹ * ptR x i - ptR f.1 i - (1 / 2) * Pi.single (M := fun _ : Dir => ℝ) f.2 1 i := by
        simp only [finePtSites, jointLinkSites, linkSites, Sum.elim_inr, Pi.sub_apply, Pi.smul_apply,
          smul_eq_mul, midpt, Pi.add_apply]
        ring
      rw [hd]
      rcases (show coarseZ b f.1 = x ∨ coarseZ b f.tgt = x from h) with h | h
      · subst h
        have := hδ (1 / 2) (by norm_num) le_rfl
        rw [hz, show ptR f.1 i - ptR f.1 i - 1 / 2 * Pi.single (M := fun _ : Dir => ℝ) f.2 1 i =
          -(1 / 2 * Pi.single (M := fun _ : Dir => ℝ) f.2 1 i) by ring, abs_neg]
        exact this
      · subst h
        have := hδ (1 / 2) (by norm_num) le_rfl
        have e1 : ptR f.tgt i = ptR f.1 i + Pi.single (M := fun _ : Dir => ℝ) f.2 1 i := by
          by_cases hi : i = f.2
          · subst hi; simp [ptR, Link.tgt, unit]
          · simp [ptR, Link.tgt, unit, Pi.single_eq_of_ne hi]
        rw [hz, e1, show ptR f.1 i + Pi.single (M := fun _ : Dir => ℝ) f.2 1 i - ptR f.1 i -
          1 / 2 * Pi.single (M := fun _ : Dir => ℝ) f.2 1 i = 1 / 2 * Pi.single (M := fun _ : Dir => ℝ) f.2 1 i by
          ring]
        exact this
  unfold esq
  calc ∑ i, ((finePtSites b).pos x - (jointLinkSites b).pos e) i ^ 2 ≤ ∑ _i : Dir, (1 / 2 : ℝ) ^ 2 := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hc i) 2
    _ = 1 := by simp [Finset.card_univ]; norm_num

private theorem chiR_eq_one {χ : ℝ → ℝ} (hχ : IsCutoff χ) {R : ℝ} (hR : 1 ≤ R) {v : Dir → ℝ} (hv : esq v ≤ 1) :
    chiR χ R v = 1 := by
  have h0 : 0 ≤ esq v := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hR2 : (1 : ℝ) ≤ R ^ 2 := by nlinarith
  refine hχ.2.2.1 _ (div_nonneg h0 (by positivity)) ?_
  rw [div_le_one (by positivity)]
  linarith

variable {ε c₀ c₁ : ℝ} {Cj₀ Cj₁ : ℕ → ℝ}

/-- **`𝔟(χ_Rℳ) = 𝔟(ℳ)`** on the joint space (B:722, B:732), for `R ≥ 1`. -/
theorem wardBg_cut (K : Construction N ε) (W0 : LocalAction N c₀ Cj₀) (X : Lie N) (W1 : LocalAction N c₁ Cj₁)
    (H : HaarChart N) {χ : ℝ → ℝ} (hχ : IsCutoff χ) {R : ℝ} (hR : 1 ≤ R) (M : TKer N (Pt ℤ) JLink) (j : JLab N)
    (n : Fin 3) :
    wardBg (jointSpace K W0 X W1 H).toLoopGauge
        (M.cutoff (finePtSites K.b) (jointLinkSites K.b) (chiR χ R)).lab j n =
      wardBg (jointSpace K W0 X W1 H).toLoopGauge M.lab j n := by
  have hb : K.b ≠ 0 := by have := K.three_le_b; omega
  unfold wardBg
  refine tsum_congr fun p => ?_
  by_cases hp : ∀ m, jointDker K.b X ![p.1] m j.1 p.2.1 j.2 p.2.2 = 0
  · have h0 : YMFlow.Lib.Ward.T3.mk ((jointSpace K W0 X W1 H).dV 1 ![p.1] j p.2) = 0 := YMFlow.Lib.Ward.T3.ext hp
    rw [YMFlow.Lib.Ward.T3.coefProd_two, YMFlow.Lib.Ward.T3.coefProd_two, h0, zero_mul, zero_mul]
  · push Not at hp
    obtain ⟨m, hm⟩ := hp
    obtain ⟨h1, h2⟩ := jointDker_one_local hb X p.1 m j.1 p.2.1 j.2 p.2.2 hm
    have hc : chiR χ R ((finePtSites K.b).pos p.2.1 - (jointLinkSites K.b).pos p.1.1) = 1 := by
      rw [h1]; exact chiR_eq_one hχ hR (jEnd_esq hb h2)
    have e : (fun m => (M.cutoff (finePtSites K.b) (jointLinkSites K.b) (chiR χ R)).lab m p.2 p.1) =
        fun m => M.lab m p.2 p.1 := by
      funext m
      simp only [TKer.lab, TKer.cutoff, hc, one_smul]
    rw [e]

/-- The weight `χ_R` of the displacement is invariant under the coarse translations of the fine points and the
joint links. -/
theorem chiR_shift {b : ℕ} (hb : 1 ≤ b) (χ : ℝ → ℝ) (R : ℝ) (u : Pt ℤ) (s : Pt ℤ) (s' : JLink) :
    chiR χ R ((finePtSites b).pos ((finePtSites b).shift u s) - (jointLinkSites b).pos ((jointLinkSites b).shift u s'))
      = chiR χ R ((finePtSites b).pos s - (jointLinkSites b).pos s') := by
  have h1 : (finePtSites b).pos ((finePtSites b).shift u s) = (finePtSites b).pos s + ptR u :=
    YMFlow.Lib.Resolvent.pos_shift JSpace.fineP hb u s
  have h2 : (jointLinkSites b).pos ((jointLinkSites b).shift u s') = (jointLinkSites b).pos s' + ptR u :=
    YMFlow.Lib.Resolvent.pos_shift JSpace.joint hb u s'
  rw [h1, h2, add_sub_add_right_eq_sub]

/-- The weight `χ_R` of the displacement is invariant under the inversion. -/
theorem chiR_inv (b : ℕ) (χ : ℝ → ℝ) (R : ℝ) (s : Pt ℤ) (s' : JLink) :
    chiR χ R ((finePtSites b).pos ((finePtSites b).inv s) - (jointLinkSites b).pos ((jointLinkSites b).inv s'))
      = chiR χ R ((finePtSites b).pos s - (jointLinkSites b).pos s') := by
  have h1 : (finePtSites b).pos ((finePtSites b).inv s) = -(finePtSites b).pos s := by
    show (b : ℝ)⁻¹ • ptR (-s) = -((b : ℝ)⁻¹ • ptR s)
    rw [YMFlow.Lib.Misc.ptR_neg, smul_neg]
  have h2 : (jointLinkSites b).pos ((jointLinkSites b).inv s') = -(jointLinkSites b).pos s' := by
    cases s' with
    | inl e =>
      show (b : ℝ)⁻¹ • linkSites.pos (linkSites.inv e) = -((b : ℝ)⁻¹ • linkSites.pos e)
      rw [YMFlow.Lib.Misc.pos_inv_link, smul_neg]
    | inr e => exact YMFlow.Lib.Misc.pos_inv_link e
  rw [h1, h2, neg_sub_neg, chiR, chiR, ← YMFlow.Lib.Ward.esq_neg, neg_sub]

/-- **(e.var) for the cut variation** (B:732, l.ward on the joint space): for a pair `(𝒢,𝒩)` and a kernel `ℳ` with the
symmetries of a pair whose coefficients in transport frames are bounded on the ball of radius `2R`, the two traces of
(e.var) with `δ𝒢 = -𝒟(χ_Rℳ) - (χ_Rℳ)*𝒟*`, `δ𝒩 = (χ_Rℳ)𝒦` converge absolutely, and (e.var) is `⟨𝔭,𝔟(ℳ)⟩` per coarse
cell. -/
theorem ward_cut {K : Construction N ε} (hW : Ward.Stmt N ε K) {q : ℕ} (hq : 2 ≤ q) (Fd : M2.PertFlow K q) {X : Lie N} (hX : ‖X‖ = 1)
    (H : HaarChart N) {χ : ℝ → ℝ} (hχ : IsCutoff χ) {R : ℝ} (hR : 2 ≤ R) {G : TKer N JLink JLink}
    {Nk : TKer N (Pt ℤ) JLink}
    (hP : IsPairS X (fun _ => True) (jointLinkSites K.b) (finePtSites K.b) (jointKker K (Fd.Winf 0) X)
      (jointDker K.b X (l := 0) ![]) TKer.one G Nk)
    {M : TKer N (Pt ℤ) JLink} (hM : M.PairSymm X (finePtSites K.b) (jointLinkSites K.b)) {B : ℝ}
    (hB : ∀ (j : Fin 3) s s' α β, enorm4 ((finePtSites K.b).pos s - (jointLinkSites K.b).pos s') ≤ 2 * R →
      |taylorCoeff j (fun t => M.frame X (finePtSites K.b) (jointLinkSites K.b) t s s' α β)| ≤ B) :
    let S := jointSpace K (Fd.Winf 0) X (Fd.Winf 1) H
    let Mc := M.cutoff (finePtSites K.b) (jointLinkSites K.b) (chiR χ R)
    let D := jointDker K.b X (l := 0) ![]
    let Kj := jointKker K (Fd.Winf 0) X
    FunctionalVarAbsConv S G.lab Nk.lab (-(D.mul Mc) - Mc.adj.mul D.adj).lab (Mc.mul Kj).lab ∧ ∀ n : Fin 3,
      S.functionalVar G.lab Nk.lab (-(D.mul Mc) - Mc.adj.mul D.adj).lab (Mc.mul Kj).lab n =
        ∑' c, coefProd ![fun m => S.tadpole G.lab Nk.lab (S.cell c) m, wardBg S.toLoopGauge M.lab (S.cell c)] n := by
  intro S Mc D Kj
  have hb : 1 ≤ K.b := by have := K.three_le_b; omega
  have hc := YMFlow.Lib.Ward.isCut_chi hχ hR
  have hs : Mc.PairSymm X (finePtSites K.b) (jointLinkSites K.b) :=
    pairSymm_cutoff (chiR_shift hb χ R) (chiR_inv K.b χ R) hc.le hM
  have hr : Mc.RapidDecay X (finePtSites K.b) (jointLinkSites K.b) :=
    rapidDecay_cutoff hc.R0 hc.le hc.zero hB
  have hw := (((hW q hq Fd X hX H).2.2.2.2.2 G Nk hP).2.2 Mc hs).2.2.2.2 hr
  have e : ∀ c, wardBg S.toLoopGauge Mc.lab (S.cell c) = wardBg S.toLoopGauge M.lab (S.cell c) :=
    fun c => funext fun m => wardBg_cut K (Fd.Winf 0) X (Fd.Winf 1) H hχ (by linarith) M _ m
  exact ⟨hw.1, fun n => (hw.2 n).trans (tsum_congr fun c => by rw [e c])⟩

end YMFlow.M3.Proofs.Compare
