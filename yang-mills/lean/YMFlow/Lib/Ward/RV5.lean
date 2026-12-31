module

public import YMFlow.Lib.Ward.RV4

/-!
# YMFlow.Lib.Ward.RV5

Library subject `Ward`: the vertices of `𝒲 = W_{∞,1} - log 𝔥` on the joint space and on one lattice have the
properties `VOk` of the coefficients of a vertex, at every order `≥ 1`; `IsVertex` at the orders `≥ 3`.

* `frg_coord`: functions of one coordinate each as a covariant action of finite range.
* `frg_haar`: the Haar densities.
* `vok_jointWVert`, `isVertex_jointWVert`, `vok_calWVert`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.Ward

open scoped Topology
open Filter YMFlow YMFlow.M3
open YMFlow.Lib.Taylor (phT dD SmL extK SliceNhd)
open YMFlow.Lib.SUChart (Ex matActLin)
variable {N : ℕ}

/-! ## Functions of one coordinate -/

/-- A family of functions of one coordinate each, covariant under the magnetic translations and invariant under `exp(x ad_X)`. -/
theorem frg_coord {Ix P : Type} [DecidableEq Ix] {X : Lie N} {dF : SiteData Ix} {j : P → Ix} (hj : Function.Injective j)
    {h : P → ℝ → Lie N → ℝ} {sh : Pt ℤ → P → P} (hneg : ∀ u p, sh (-u) (sh u p) = p) (hsh : ∀ u p, j (sh u p) = dF.shift u (j p))
    (hs : ∀ p t (n : ℕ), ContDiffAt ℝ n (fun q : ℝ × Lie N => h p q.1 q.2) (t, 0)) (h0 : ∀ p t, h p t 0 = 0)
    (hcv : ∀ u p t, ∀ᶠ Y in 𝓝 (0 : Lie N), h (sh u p) t Y = h p t (matActLin (phT X t u (dF.pos (j p))) Y))
    (hrot : ∀ x p t, ∀ᶠ Y in 𝓝 (0 : Lie N), h p t Y = h p t (matActLin (Ex X x) Y)) :
    FRG X dF (fun p => {j p}) (fun p t (A : Ix → Lie N) => h p t (A (j p))) 1 sh where
  pos := one_pos
  dep p t A A' hA := congrArg (h p t) (hA _ (Finset.mem_singleton_self _))
  fin i := by
    refine (Set.Subsingleton.finite fun p hp q hq => hj ?_)
    rw [← Finset.mem_singleton.1 hp, ← Finset.mem_singleton.1 hq]
  sm p t _ n := by
    have h1 : ContDiffAt ℝ n (fun q : ℝ × Lie N => h p q.1 q.2)
        ((fun q : ℝ × (({j p} : Finset Ix) → Lie N) => (q.1, extK {j p} q.2 (j p))) (t, 0)) := by
      show ContDiffAt ℝ n _ (t, extK {j p} 0 (j p))
      rw [YMFlow.Lib.Taylor.extK_zero]; exact hs p t n
    exact h1.comp (t, 0) (contDiff_fst.prodMk (contDiff_extK _ (j p))).contDiffAt
  zero p t _ := h0 p t
  neg := hneg
  cv u p t _ := ⟨_, sliceNhd_coord (j (sh u p)) (hcv u p t), fun A hA => by
    have : h (sh u p) t (A (j (sh u p))) = _ := hA
    rw [this, hsh]⟩
  rot x p t _ := ⟨_, sliceNhd_coord (j p) (hrot x p t), fun A hA => hA⟩

/-! ## The Haar densities -/

section Haar

variable (H : HaarChart N) (X : Lie N)

theorem hL_smooth (k : Link ℤ) (t : ℝ) (n : ℕ) : ContDiffAt ℝ n (fun q : ℝ × Lie N => hL H X k q.1 q.2) (t, 0) := by
  have h1 : ContDiffAt ℝ n (logUpsilonNeg H) ((fun q : ℝ × Lie N => matAct (Upsilon X q.1 (ptR k.1) (midpt k)) q.2) (t, 0)) := by
    show ContDiffAt ℝ n _ (matAct _ 0)
    rw [YMFlow.Lib.Misc.matAct_zero]; exact contDiffAt_logUps H n
  exact h1.comp (t, 0) (contDiff_matAct_Upsilon X _ _).contDiffAt

/-- The Haar density at a link is invariant under `exp(x ad_X)`. -/
theorem hL_rot (x : ℝ) (k : Link ℤ) (t : ℝ) : ∀ᶠ Y in 𝓝 (0 : Lie N), hL H X k t Y = hL H X k t (matActLin (Ex X x) Y) := by
  filter_upwards [(tendsto_matActL (Upsilon X t (ptR k.1) (midpt k))).eventually (Metric.ball_mem_nhds 0 H.r_pos)] with Y hY
  have e : matActLin (Upsilon X t (ptR k.1) (midpt k)) (matActLin (Ex X x) Y) =
      adSU (expSU (x • X)) (matActLin (Upsilon X t (ptR k.1) (midpt k)) Y) := by
    show matAct _ (matAct _ _) = adSU _ (matAct _ _)
    rw [YMFlow.Lib.SUChart.adSU_expSU_eq, ← YMFlow.Lib.SUChart.matAct_mul, ← YMFlow.Lib.SUChart.matAct_mul,
      YMFlow.Lib.SUChart.Upsilon_eq_Ex, (YMFlow.Lib.SUChart.commute_Ex X _ x).eq]
  unfold hL
  rw [e, logUps_ad H _ hY]

theorem hL_zero (k : Link ℤ) (t : ℝ) : hL H X k t 0 = 0 := by unfold hL; rw [map_zero, logUpsilonNeg_zero]

/-- The Haar densities on one lattice. -/
theorem frg_haar : FRG X linkSites (fun e : Link ℤ => {e}) (fun e t (A : Link ℤ → Lie N) => hL H X e t (A e)) 1 linkSites.shift :=
  frg_coord (j := id) Function.injective_id (h := hL H X) sok_link.neg (fun _ _ => rfl) (hL_smooth H X) (hL_zero H X)
    (fun u p t => (gaugeC_one H X).ch u p t) (hL_rot H X)

variable {b : ℕ} (hb : 0 < b)

include hb

/-- The Haar densities of the fine links on the joint space. -/
theorem frg_haar_fine : FRG X (jointLinkSites b) (fun e : Link ℤ => {(.inl e : JLink)})
    (fun e t (A : JLink → Lie N) => hL H (fineX b X) e t (A (.inl e))) 1 (fineLinkSites b).shift :=
  frg_coord (dF := jointLinkSites b) (j := Sum.inl) Sum.inl_injective (h := hL H (fineX b X))
    (fun u e => Sum.inl_injective ((sok_jointLink hb).neg u (.inl e))) (fun _ _ => rfl) (hL_smooth H _) (hL_zero H _)
    (fun u e t => by
      filter_upwards [(gaugeC_one H (fineX b X)).ch (coarseZ b u) e t] with Y hY
      refine hY.trans ?_
      rw [phT_fine hb]; rfl)
    fun x e t => by
      have h := hL_rot H (fineX b X) ((b : ℝ) ^ 2 * x) e t
      rw [Ex_fineX hb] at h
      exact h

/-- The Haar densities of the coarse links on the joint space. -/
theorem frg_haar_coarse : FRG X (jointLinkSites b) (fun e : Link ℤ => {(.inr e : JLink)})
    (fun e t (A : JLink → Lie N) => hL H X e t (A (.inr e))) 1 linkSites.shift :=
  frg_coord (dF := jointLinkSites b) (j := Sum.inr) Sum.inr_injective (h := hL H X)
    (fun u e => Sum.inr_injective ((sok_jointLink hb).neg u (.inr e))) (fun _ _ => rfl) (hL_smooth H X) (hL_zero H X)
    (fun u e t => (gaugeC_one H X).ch u e t) (hL_rot H X)

end Haar

/-! ## The vertices of `𝒲` -/

theorem SmL_add {Ix : Type} [DecidableEq Ix] {n : ℕ} {F G : (Ix → Lie N) → ℝ} {l : List (Ix × Lie N)} (hF : SmL n F 0 l)
    (hG : SmL n G 0 l) : SmL n (fun A => F A + G A) 0 l := ContDiffAt.add hF hG

section W

variable {c₁ : ℝ} {Cj₁ : ℕ → ℝ} (X : Lie N) (H : HaarChart N)

/-- **The vertices of `𝒲` on the joint space** (`jointWVert`), every order `≥ 1`. -/
theorem vok_jointWVert {ε : ℝ} (K : Construction N ε) (W1 : LocalAction N c₁ Cj₁) (m : ℕ) : VOk X (jointLinkSites K.b)
    fun (_ : Unit) (cfg : Fin (m + 1) → JLab N) => T3.mk (jointWVert K W1 H X cfg) := by
  have hb := YMFlow.Lib.Misc.K_b_pos K
  have hF := frg_haar_fine H X hb
  have hC := frg_haar_coarse H X hb
  have e : (fun (_ : Unit) (cfg : Fin (m + 1) → JLab N) => T3.mk (jointWVert K W1 H X cfg)) = fun _ cfg =>
      tT (emb (PhL W1.toLocalTerms (fineX K.b X)) (List.ofFn cfg)) +
        tT (PhG (fun e t (A : JLink → Lie N) => hL H (fineX K.b X) e t (A (.inl e))) (List.ofFn cfg)) +
          tT (PhG (fun e t (A : JLink → Lie N) => hL H X e t (A (.inr e))) (List.ofFn cfg)) := by
    funext _ cfg
    have hl : List.ofFn cfg ≠ [] := by rw [ne_eq, List.ofFn_eq_nil_iff]; omega
    have c1 := emb_cd W1.toLocalTerms (fineX K.b X) cfg
    have c2 : ContDiffAt ℝ 2 (PhG (fun e t (A : JLink → Lie N) => hL H (fineX K.b X) e t (A (.inl e))) (List.ofFn cfg)) 0 := by
      rw [List.ofFn_succ]; exact hF.cd _ _
    have c3 : ContDiffAt ℝ 2 (PhG (fun e t (A : JLink → Lie N) => hL H X e t (A (.inr e))) (List.ofFn cfg)) 0 := by
      rw [List.ofFn_succ]; exact hC.cd _ _
    rw [← tT_add c1 c2, ← tT_add (c1.add c2) c3]
    refine tT_congr (hF.ev_lt.mono fun t ht => ?_)
    obtain ⟨f1, f2⟩ := hF.dD_total ht (List.ofFn cfg)
    obtain ⟨g1, g2⟩ := hC.dD_total ht (List.ofFn cfg)
    have e1 := labDeriv_eq (fun A : JLink → Lie N => W1.diff (magField (fineX K.b X) t) (transField (fineX K.b X) t (jFine A)) +
      (∑' e, hL H (fineX K.b X) e t (A (.inl e))) + ∑' e, hL H X e t (A (.inr e))) cfg
    refine e1.trans ?_
    rw [dD_add (SmL_add (SmL_fineDiff _ _ t _ _) f1) g1, dD_add (SmL_fineDiff _ _ t _ _) f1, dD_fineDiff _ _ t hl, f2 hl, g2 hl]
  rw [e]
  exact ((vok_emb X W1.toLocalTerms hb m).add (hF.vok (sok_jointLink hb) m)).add (hC.vok (sok_jointLink hb) m)

/-- **The vertices of `𝒲` on one lattice** (`calWVert`), every order `≥ 1`. -/
theorem vok_calWVert (W1 : LocalTerms N c₁ Cj₁) (m : ℕ) : VOk X linkSites
    fun (_ : Unit) (cfg : Fin (m + 1) → FLab N) => T3.mk (calWVert W1 H X cfg) := by
  have hF := frg_haar H X
  have e : (fun (_ : Unit) (cfg : Fin (m + 1) → FLab N) => T3.mk (calWVert W1 H X cfg)) = fun _ cfg =>
      tT (PhL W1 X (List.ofFn cfg)) + tT (PhG (fun e t (A : Link ℤ → Lie N) => hL H X e t (A e)) (List.ofFn cfg)) := by
    funext _ cfg
    have hl : List.ofFn cfg ≠ [] := by rw [ne_eq, List.ofFn_eq_nil_iff]; omega
    have c2 : ContDiffAt ℝ 2 (PhG (fun e t (A : Link ℤ → Lie N) => hL H X e t (A e)) (List.ofFn cfg)) 0 := by
      rw [List.ofFn_succ]; exact hF.cd _ _
    rw [← tT_add (contDiff_PhL W1 X m cfg 2).contDiffAt c2]
    refine tT_congr (hF.ev_lt.mono fun t ht => ?_)
    refine congrArg₂ (· + ·) (PhL_ofFn W1 X cfg t).symm ?_
    rw [← (hF.dD_total ht (List.ofFn cfg)).2 hl, List.map_ofFn]
    exact (YMFlow.Lib.Taylor.dD_ofFn_dirDeriv _ _ _ _).symm
  rw [e]
  exact (vok_PhL W1 X m).add (hF.vok sok_link m)

end W

end YMFlow.Lib.Ward
