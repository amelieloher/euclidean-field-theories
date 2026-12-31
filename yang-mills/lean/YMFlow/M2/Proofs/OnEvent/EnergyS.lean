module

public import YMFlow.M2.Proofs.OnEvent.EnergyN
public import YMFlow.M2.Proofs.OnEvent.SbarT
public import YMFlow.M2.Proofs.OnEvent.RemT
public import YMFlow.M2.Proofs.OnEvent.ExactS
public import YMFlow.M2.Proofs.OnEvent.TaylorOp
public import YMFlow.M2.Proofs.OnEvent.TaylorGT
public import YMFlow.Lib.SUChart.SUChart07
public import YMFlow.Lib.OneStep.XM1
import YMFlow.Lib.Gaussian.Gaussian05

/-!
# OnEvent: the energy `H_{m+1}` against the cover terms of `S̄_{m+1}` (Step 5 and Step 1, 09:322-324, 09:372-378)
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.OnEvent

open MeasureTheory Finset YMFlow YMFlow.M2
open scoped ENNReal

variable {N : ℕ} {ε : ℝ} {K : Construction N ε} {L : ℕ+}

theorem link_of_cubeL {o : Pt ℤ} {R : ℕ} {e : Link ℤ} (h : e ∈ cubeL o R) :
    LinkOfCubeT (proj L o) R (projLink L e) := by
  obtain ⟨h1, h2⟩ := mem_cubeL.1 h
  refine ⟨⟨e.1 - o, h1, ?_⟩, ⟨e.tgt - o, h2, ?_⟩⟩
  · funext i; simp [projLink, proj]
  · rw [tgt_apply]
    funext i
    simp only [projLink, proj, Link.tgt, Pi.add_apply, Pi.sub_apply, unit, Pi.single_apply]
    split_ifs <;> push_cast <;> ring

/-- The restriction of a field to the links of `X`. -/
def rsX (X : Finset (Link (Torus L))) : Field (Torus L) (Lie N) →L[ℝ] Field (Torus L) (Lie N) :=
  ContinuousLinearMap.pi fun e => if e ∈ X then ContinuousLinearMap.proj e else 0

theorem rsX_apply (X : Finset (Link (Torus L))) (B : Field (Torus L) (Lie N)) (e : Link (Torus L)) :
    rsX X B e = if e ∈ X then B e else 0 := by
  simp only [rsX, ContinuousLinearMap.pi_apply]
  split_ifs <;> rfl

theorem rsX_vC (X : Finset (Link (Torus L))) {b : Cs L N} (h : b.1 ∈ X) : rsX X (vC b) = vC b := by
  funext e
  rw [rsX_apply]
  by_cases he : e ∈ X
  · rw [if_pos he]
  · rw [if_neg he]
    have : e ≠ b.1 := fun h' => he (h' ▸ h)
    simp [vC, atLink, this]

theorem sbar_contDiff (hR : Remainder.Stmt N ε K) (F : Flow K) {m : ℕ} (hm : F.Def m) (s : ℝ) :
    ContDiff ℝ 3 fun A : Field (Torus (F.side m)) (Lie N) => F.Sbar m hm (expField (s • A)) := by
  simp only [sbar_eq]
  exact (rem_contDiff hR F hm _).comp (contDiff_const_smul _)

/-- The field `A` with `exp(sA) = V₀` which is `B` on the links of the cube. -/
theorem exists_fill (hN : 0 < N) {s : ℝ} (hs : 0 < s) (V₀ : Field (Torus L) (SU N)) (Y : Link (Torus L) → Prop)
    (B : Field (Torus L) (Lie N)) (h : ∀ f, Y f → expSU (s • B f) = V₀ f) :
    ∃ A : Field (Torus L) (Lie N), expField (s • A) = V₀ ∧ ∀ f, Y f → A f = B f := by
  classical
  choose z hz _ using fun f => YMFlow.Lib.SUChart.exists_log hN (fun _ hV => YMFlow.Lib.SUChart.diag_unitary hV) (V₀ f)
  refine ⟨fun f => if Y f then B f else s⁻¹ • z f, funext fun f => ?_, fun f hf => if_pos hf⟩
  show expSU (s • if Y f then B f else s⁻¹ • z f) = V₀ f
  split_ifs with hf
  · exact h f hf
  · rw [smul_smul, mul_inv_cancel₀ hs.ne', one_smul, hz]

/-- **`S̄` in the coordinates of few links**: its derivatives are those of `A ↦ S̄(exp(sA))`. -/
theorem itD_sbar (hR : Remainder.Stmt N ε K) (F : Flow K) {m : ℕ} (hm : F.Def m) (s : ℝ)
    {X : Finset (Link (Torus (F.side m)))} {V₀ : Field (Torus (F.side m)) (SU N)} {A B₀ : Field (Torus (F.side m)) (Lie N)}
    (hA : expField (s • A) = V₀) (hAB : ∀ f ∈ X, A f = B₀ f) :
    ContDiffAt ℝ 3 (fun B => F.Sbar m hm (wB (· ∈ X) s V₀ B)) B₀ ∧ ∀ j ≤ 3, ∀ w : Fin j → Cs (F.side m) N,
      (∀ i, (w i).1 ∈ X) → itD vC (fun B => F.Sbar m hm (wB (· ∈ X) s V₀ B)) (List.ofFn w) B₀ =
        dirDeriv (fun A : Field (Torus (F.side m)) (Lie N) => F.Sbar m hm (expField (s • A))) A (fun i => (w i).1)
          fun i => lieBasis N (w i).2 := by
  have e : (fun B => F.Sbar m hm (wB (· ∈ X) s V₀ B)) = fun B =>
      (fun A : Field (Torus (F.side m)) (Lie N) => F.Sbar m hm (expField (s • A))) ((A - rsX X A) + rsX X B) := by
    funext B
    beta_reduce
    congr 1
    funext f
    rw [wB, ← hA]
    show _ = expSU (s • (A f - rsX X A f + rsX X B f))
    rw [rsX_apply, rsX_apply]
    split_ifs with h
    · rw [sub_self, zero_add]
    · rw [sub_zero, add_zero]; rfl
  have h0 : (A - rsX X A) + rsX X B₀ = A := by
    funext f
    show A f - rsX X A f + rsX X B₀ f = A f
    rw [rsX_apply, rsX_apply]
    split_ifs with h
    · rw [hAB f h]; abel
    · rw [sub_zero, add_zero]
  have hc := sbar_contDiff hR F hm s
  refine ⟨?_, fun j hj w hw => ?_⟩
  · rw [e]; exact (hc.comp (contDiff_const.add (rsX X).contDiff)).contDiffAt
  · have hcj : ContDiff ℝ j fun A : Field (Torus (F.side m)) (Lie N) => F.Sbar m hm (expField (s • A)) :=
      hc.of_le (by exact_mod_cast hj)
    rw [e, itD_comp_affine (rsX X) (A - rsX X A)
      (h := fun A : Field (Torus (F.side m)) (Lie N) => F.Sbar m hm (expField (s • A))) _
      (by rw [List.length_ofFn]; exact hcj.contDiffAt), h0, ← itD_vC hcj.contDiffAt]
    refine congrFun (itD_congr_dir _ fun b hb => ?_) _
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hb
    exact rsX_vC X (hw i)

theorem efb_mono {c C β β' R : ℝ} (hc : 0 < c) (hC : 0 < C) (hβ' : 3 ≤ β') (h : β' ≤ β) (hR : 0 ≤ R) :
    efb c C β' R ≤ efb c C β R := by
  have h0 : 0 < β' := by linarith
  have hl := Lib.Gaussian.one_le_log hβ'
  have hl2 := Real.log_le_log h0 h
  unfold efb
  refine mul_le_mul (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow h0.le h hC.le) hC.le) ?_ (Real.exp_pos _).le
    (by have : 0 < β := by linarith
        positivity)
  rw [Real.exp_le_exp, neg_div, neg_div, neg_le_neg_iff]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)

/-- **The terms of `S̄_{m+1}` on the event**: the field of the torus against the lifted field. -/
theorem sbar_event (hR : Remainder.Stmt N ε K) (hN : 0 < N) {c₁ : ℝ} (hc₁ : LogRadius N c₁) {χ₀ : ℝ → ℝ} {D : ℝ} (M : ℝ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (F : Flow K) (m : ℕ) (hm1 : F.Def (m + 1)) (S : EventSetting F m hm1 c₁ χ₀ D),
    12 ≤ Real.log (F.βs m) → ∀ o : Pt ℤ, proj (F.side (m + 1)) o = S.o → ∀ j < 3, ∀ es : Fin (j + 1) → Link ℤ,
    (∀ i, es i ∈ cubeL o S.RY) → (∀ i, (pdist (es i).1 o : ℝ) ≤ Real.log (F.βs m) ^ 4) →
    ∀ X : Finset (Link (Torus (F.side (m + 1)))), (∀ i, projLink _ (es i) ∈ X) → (∀ f ∈ X, ∃ i, projLink _ (es i) = f) →
    ∀ V ∈ S.𝒰, ContDiffAt ℝ 3 (fun B => F.Sbar (m + 1) hm1 (wB (· ∈ X) S.s (gaugeAct (S.g V) V) B)) (S.Bfld V) ∧
      ∀ as : Fin (j + 1) → LieIdx N,
      |itD vC (fun B => F.Sbar (m + 1) hm1 (wB (· ∈ X) S.s (gaugeAct (S.g V) V) B))
          (wL (fun i => projLink (F.side (m + 1)) (es i)) as) (S.Bfld V) -
        ∑' i, dirDeriv (F.sbarTerm (m + 1) hm1 (F.βs m ^ (-(1 : ℝ) / 2)) i) (cubeLift o S.RY (S.Bfld V)) es
          fun i => lieBasis N (as i)| ≤ A * F.βs m ^ (-M) := by
  obtain ⟨c, C, hc, hC, hcov⟩ := sbar_cover hR
  obtain ⟨A, hA0, hA⟩ := (sm_exp hc).pb_mul (((Pb.const 3).mul (Pb.const C)).mul (Pb.rpow C)) M
  refine ⟨A, hA0, fun F m hm1 S hl o ho j hj es hes hd X hX hX' V hV => ?_⟩
  have hβ3 := YMFlow.Lib.Misc.three_le_beta hm1.prev
  have hs : 0 < S.s := YMFlow.Lib.Graphs.s_pos S
  have hcube : ∀ f, LinkOfCubeT S.o S.RY f → expSU (S.s • S.Bfld V f) = gaugeAct (S.g V) V f := fun f hf => by
    have h := congrFun (wB_Bfld hc₁ S (LinkOfCubeT S.o S.RY) (fun _ h => h) hV) f
    rwa [wB, if_pos hf] at h
  obtain ⟨Af, hAf, hAB⟩ := exists_fill hN hs (gaugeAct (S.g V) V) (LinkOfCubeT S.o S.RY) (S.Bfld V) hcube
  have hXc : ∀ f ∈ X, Af f = S.Bfld V f := fun f hf => by
    obtain ⟨i, rfl⟩ := hX' f hf
    exact hAB _ (ho ▸ link_of_cubeL (hes i))
  obtain ⟨h1, h2⟩ := itD_sbar hR F hm1 S.s hAf hXc
  refine ⟨h1, fun as => ?_⟩
  have hss : S.s = F.βs m ^ (-(1 : ℝ) / 2) := by
    show F.βs m ^ (-(1 / 2 : ℝ)) = _; rw [neg_div]
  rw [h2 (j + 1) (by omega) (fun i => (projLink _ (es i), as i)) hX, hss]
  set l := Real.log (F.βs m) with hldef
  have h45 : 12 * l ^ 4 ≤ l ^ 5 := by rw [pow_succ l 4]; nlinarith [pow_nonneg (by linarith : 0 ≤ l) 4]
  have h56 : 12 * l ^ 5 ≤ l ^ 6 := by rw [pow_succ l 5]; nlinarith [pow_nonneg (by linarith : 0 ≤ l) 5]
  have h4 : 1 ≤ l ^ 4 := one_le_pow₀ (by linarith)
  have hlo : l ^ (6 : ℕ) ≤ 2 * (S.RY : ℝ) + 1 := S.RY_lo
  have hsd : 2 * (S.RY : ℝ) + 1 < ((F.side (m + 1) : ℕ) : ℝ) := by exact_mod_cast S.RY_side
  have hag : ∀ f, (ldist (es 0) f : ℝ) < l ^ 5 →
      Af (projLink (F.side (m + 1)) f) = cubeLift o S.RY (S.Bfld V) f := fun f hf => by
    have h3 := pd_tri f.1 (es 0).1 o
    have h5 : (ldist (es 0) f : ℝ) = pdist f.1 (es 0).1 := pd_comm _ _
    have h6 : pdist f.1 o ≤ S.RY - 1 := by
      have : (pdist f.1 o : ℝ) + 1 ≤ S.RY := by linarith [hd 0]
      have : pdist f.1 o + 1 ≤ S.RY := by exact_mod_cast this
      omega
    have h7 := pd_inCube.2 h6
    have hpos := S.RY_pos
    have h8 : f ∈ cubeL o S.RY := mem_cubeL.2 ⟨YMFlow.Lib.LatticeSym.inCube_mono h7 (by omega), by
      have := pd_tgt f h7; rwa [Nat.sub_add_cancel hpos] at this⟩
    rw [cubeLift_mem _ h8]
    exact hAB _ (ho ▸ link_of_cubeL h8)
  have hmain := hcov F (m + 1) hm1 (F.βs m ^ (-(1 : ℝ) / 2)) (Real.rpow_nonneg (by linarith) _) (scale_le F hm1) Af
    (cubeLift o S.RY (S.Bfld V)) (es 0) (l ^ 5) (2 * l ^ 4) (by positivity) hag (by linarith) j (by omega)
    (Fin.tail es) (fun i => by
      have h3 := pd_tri (es 0).1 o (es i.succ).1
      rw [pd_comm o] at h3
      show (pdist (es 0).1 (es i.succ).1 : ℝ) ≤ _
      linarith [hd 0, hd i.succ]) (fun i => lieBasis N (as i)) (fun i => norm_basis _)
  rw [Fin.cons_self_tail] at hmain
  have he : (Fin.cons (projLink (F.side (m + 1)) (es 0)) fun i => projLink (F.side (m + 1)) (Fin.tail es i)) =
      fun i => projLink (F.side (m + 1)) (es i) := by
    funext i; refine Fin.cases rfl (fun _ => rfl) i
  rw [he] at hmain
  refine hmain.trans (((mul_le_mul_of_nonneg_left (efb_mono hc hC (YMFlow.Lib.Misc.three_le_beta hm1)
    (YMFlow.Lib.OneStep.beta_succ_le F hm1) (by positivity)) (by norm_num)).trans (le_of_eq ?_)).trans ((le_abs_self _).trans (hA _ hβ3)))
  unfold efb
  rw [← hldef]
  ring

/-- **`H_{m+1}` against the cover terms of `S̄_{m+1}`** on the event (Step 5). -/
theorem energy_main (hR : Remainder.Stmt N ε K) (hO : Omission.Difference N ε K) (hSE : SmoothEnergy.Stmt N ε K)
    (hA : CondLaw.PartA N ε K) (hB : CondLaw.PartB N ε K) (hN : 0 < N) {c₁ : ℝ} (hc₁ : LogRadius N c₁) {χ₀ : ℝ → ℝ}
    {D p : ℝ} (hD6 : 6 ≤ D) (hp : 1 ≤ p) (M : ℝ) :
    ∃ l₀ A : ℝ, 0 ≤ A ∧ ∀ (F : Flow K) (m : ℕ) (hm1 : F.Def (m + 1)) (S : EventSetting F m hm1 c₁ χ₀ D),
    l₀ ≤ Real.log (F.βs m) → ∀ o : Pt ℤ, proj (F.side (m + 1)) o = S.o → ∀ j < 3, ∀ es : Fin (j + 1) → Link ℤ,
    (∀ i, es i ∈ cubeL o S.RY) → (∀ i, (pdist (es i).1 o : ℝ) ≤ Real.log (F.βs m) ^ 4) →
    ∀ X : Finset (Link (Torus (F.side (m + 1)))), (∀ i, projLink _ (es i) ∈ X) → (∀ f ∈ X, ∃ i, projLink _ (es i) = f) →
    (AEMeasurable (gapQ F (m + 1) hm1 X) ((F.law (m + 1) hm1).restrict S.𝒰) ∧
      normPU (F.law (m + 1) hm1) S.𝒰 p (gapQ F (m + 1) hm1 X) ≤ ENNReal.ofReal (A * F.βs m ^ (-M))) ∧
    ∀ V ∈ S.𝒰, ∀ as : Fin (j + 1) → LieIdx N,
      |itD vC (fun B => F.energyAt (m + 1) hm1 (wB (· ∈ X) S.s (gaugeAct (S.g V) V) B))
          (wL (fun i => projLink (F.side (m + 1)) (es i)) as) (S.Bfld V) -
        ∑' i, dirDeriv (F.sbarTerm (m + 1) hm1 (F.βs m ^ (-(1 : ℝ) / 2)) i) (cubeLift o S.RY (S.Bfld V)) es
          fun i => lieBasis N (as i)| ≤ A * F.βs m ^ (-M) + A * |gapQ F (m + 1) hm1 X V| := by
  classical
  obtain ⟨r, Cc, hr, hCc, hchart⟩ := itD_chart_le N
  obtain ⟨As, hAs, hsb⟩ := sbar_event (D := D) (χ₀ := χ₀) hR hN hc₁ M
  obtain ⟨Cd, hCd, hdiff⟩ := diff_coef hO |M| (abs_nonneg _)
  obtain ⟨lg₀, Ag, hAg, hgap⟩ := gap_norm (c₁ := c₁) (χ₀ := χ₀) hSE.2.1 hD6 hp M
  obtain ⟨_, hck⟩ := hSE.1 1 le_rfl
  obtain ⟨P, hP1, hP⟩ := polylog_le D (by linarith) (by norm_num : (0 : ℝ) < 1 / 4)
  obtain ⟨Cβ, hCβ, hth⟩ := thresholds (κ := P) (t := min r 1) (by linarith) (lt_min hr one_pos)
  refine ⟨max 12 (max lg₀ (max (Real.log Cβ) (4 * (kappa N * Real.log K.b)))),
    As + Cc * Cd * 2 ^ |M| + Ag + Cc, by positivity, fun F m hm1 S hl o ho j hj es hes hd X hX hX' => ?_⟩
  have hβ3 := YMFlow.Lib.Misc.three_le_beta hm1.prev
  have hβ0 : 0 < F.βs m := by linarith
  have hl12 := (le_max_left _ _).trans hl
  have hlg := ((le_max_left _ _).trans (le_max_right _ _)).trans hl
  have hlC := (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hl
  have hlk := (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hl
  have hβC : Cβ ≤ F.βs m := (Real.log_le_log_iff (by linarith) hβ0).1 hlC
  have hpM : 0 ≤ F.βs m ^ (-M) := Real.rpow_nonneg hβ0.le _
  have hX3 : X.card ≤ 3 := by
    have h1 : X ⊆ Finset.univ.image fun i : Fin (j + 1) => projLink (F.side (m + 1)) (es i) := fun f hf => by
      obtain ⟨i, hi⟩ := hX' f hf; exact Finset.mem_image.2 ⟨i, Finset.mem_univ _, hi⟩
    exact (Finset.card_le_card h1).trans (Finset.card_image_le.trans (by simp; omega))
  obtain ⟨hg1, hg2⟩ := hgap F m hm1 S hlg X hX3
  refine ⟨⟨hg1, hg2.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ hpM))⟩, fun V hV as => ?_⟩
  · have : 0 ≤ Cc * Cd * 2 ^ |M| := by positivity
    linarith
  have hs : 0 < S.s := YMFlow.Lib.Graphs.s_pos S
  have hsB : ∀ e ∈ X, ‖S.s • S.Bfld V e‖ < r := fun e _ => by
    rw [norm_smul, Real.norm_of_nonneg hs.le]
    have h1 := (YMFlow.Lib.Graphs.norm_Bfld_le S V e).trans (hP _ hβ3)
    have h2 := (hth _ hβC).2 (-(1 / 4)) le_rfl
    calc S.s * ‖S.Bfld V e‖ ≤ F.βs m ^ (-(1 / 2 : ℝ)) * (P * F.βs m ^ (1 / 4 : ℝ)) := mul_le_mul_of_nonneg_left h1 hs.le
      _ = P * (F.βs m ^ (-(1 / 2 : ℝ)) * F.βs m ^ (1 / 4 : ℝ)) := by ring
      _ = P * F.βs m ^ (-(1 / 4 : ℝ)) := by rw [← Real.rpow_add hβ0]; norm_num
      _ < r := h2.trans_le (min_le_left _ _)
  have hXc : ∀ e ∈ X, LinkOfCubeT S.o S.RY e := fun e he => by
    obtain ⟨i, rfl⟩ := hX' e he; exact ho ▸ link_of_cubeL (hes i)
  have hexp : ∀ e ∈ X, expSU (S.s • S.Bfld V e) = gaugeAct (S.g V) V e := fun e he => by
    have h := congrFun (wB_Bfld hc₁ S (· ∈ X) hXc hV) e
    rwa [wB, if_pos he] at h
  have hgk := (hck F (m + 1) hm1).1
  obtain ⟨g1, g2⟩ := hchart _ X hX3 _ _ S.s (S.Bfld V) hs.le (s_le_one S) hsB hexp (chF_smooth hgk (gaugeAct (S.g V) V))
  obtain ⟨d1, d2⟩ := hchart _ X hX3 (fun V => F.S (m + 1) hm1 V - F.Sbar (m + 1) hm1 V) _ S.s (S.Bfld V) hs.le (s_le_one S) hsB hexp
    (chF_smooth (diff_isCk F (m + 1) hm1) (gaugeAct (S.g V) V))
  obtain ⟨s1, s2⟩ := hsb F m hm1 S hl12 o ho j hj es hes hd X hX hX' V hV
  have hgq := g2 |gapQ F (m + 1) hm1 X V| (abs_nonneg _) (fun i h1 h3 es' he Ys hY =>
    (gap_coef hA hB F (m + 1) hm1 hgk X (S.g V) V i h1 h3 es' he Ys hY).trans (le_abs_self _)) (j + 1) (by omega) (by omega)
    (fun i => (projLink _ (es i), as i))
  have hβ' : F.βs (m + 1) ^ (-|M|) ≤ 2 ^ |M| * F.βs m ^ (-M) := by
    have hh := beta_half F hm1 (hlk.trans (by linarith [Real.log_le_sub_one_of_pos hβ0]))
    have h1 := Real.rpow_le_rpow_of_nonpos (by linarith) hh (neg_nonpos.2 (abs_nonneg M))
    refine h1.trans ?_
    rw [Real.div_rpow hβ0.le two_pos.le, Real.rpow_neg two_pos.le, div_inv_eq_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by linarith) (neg_le_neg (le_abs_self M)))
      (by positivity)
  have hdq := d2 (Cd * (2 ^ |M| * F.βs m ^ (-M))) (by positivity) (fun i h1 h3 es' _ Ys hY =>
    (hdiff F (m + 1) hm1 _ i h1 h3 es' Ys hY).trans (mul_le_mul_of_nonneg_left hβ' hCd)) (j + 1) (by omega) (by omega)
    (fun i => (projLink _ (es i), as i))
  have hsum : (fun B => F.energyAt (m + 1) hm1 (wB (· ∈ X) S.s (gaugeAct (S.g V) V) B)) = fun B =>
      (SmoothEnergy.gap F (m + 1) hm1 (wB (· ∈ X) S.s (gaugeAct (S.g V) V) B) +
        (F.S (m + 1) hm1 (wB (· ∈ X) S.s (gaugeAct (S.g V) V) B) -
          F.Sbar (m + 1) hm1 (wB (· ∈ X) S.s (gaugeAct (S.g V) V) B))) +
        F.Sbar (m + 1) hm1 (wB (· ∈ X) S.s (gaugeAct (S.g V) V) B) := by
    funext B; unfold SmoothEnergy.gap; ring
  have hlen : ((wL (fun i => projLink (F.side (m + 1)) (es i)) as).length : WithTop ℕ∞) ≤ 3 := by
    rw [List.length_ofFn]; exact_mod_cast hj
  rw [hsum, itD_add _ ((g1.add d1).of_le hlen) (s1.of_le hlen), itD_add _ (g1.of_le hlen) (d1.of_le hlen)]
  have hsq := s2 as
  have a0 : ∀ a b c d : ℝ, |a + b + c - d| ≤ |a| + |b| + |c - d| := fun a b c d => by
    rw [add_sub_assoc]; exact (abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)
  refine (a0 _ _ _ _).trans ((add_le_add (add_le_add hgq hdq) hsq).trans ?_)
  have hq := abs_nonneg (gapQ F (m + 1) hm1 X V)
  have e1 : 0 ≤ (As + Cc * Cd * 2 ^ |M| + Ag) * |gapQ F (m + 1) hm1 X V| := by positivity
  have e2 : 0 ≤ (Ag + Cc) * F.βs m ^ (-M) := by positivity
  linarith

end YMFlow.M2.Proofs.OnEvent
