module

public import YMFlow.M3.Proofs.Annulus.GLoop
public import YMFlow.Lib.Misc.Misc06
public import YMFlow.M3.Proofs.Annulus.Contract
public import YMFlow.Lib.Ward.PH1
public import YMFlow.Lib.Torus.Torus05
public import YMFlow.Lib.Taylor.Taylor22

/-!
# l.annulus, helper: one configuration of the ghost graph (B:982)

A term of the ghost graph has the link `i = (0,a)` of the cell, `j = (v,d)`, `k = i`, `l = j` (the vertices
`𝒟_i`, `𝒟_j` act only at their own link) and the gauge labels at the ends `φ' ∈ ∂i`, `φ ∈ ∂j`
(`gcfg`). Its colour sum is `ψ(m_i - m_j)[tⁿ]¼Σ_{γε}F_{γε}Tr(ad_γ A₂ ad_ε A₁)` with the frames of the lines
and the triangle phases (`gconf`).
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.Annulus

open YMFlow YMFlow.Lib.SUChart
open YMFlow.Lib.Ward (T3 tT tT_mul tT_sum)

variable {N : ℕ}

/-- The end of a link: the source (`false`) or the target (`true`). -/
def endp (e : Link ℤ) (b : Bool) : Pt ℤ := if b then e.tgt else e.1

lemma Pv_endp (X : Lie N) (t : ℝ) (e : Link ℤ) (b : Bool) :
    Pv X t e (endp e b) = Upsilon X t (midpt e) (ptR (endp e b)) := by
  have h0 : e.tgt ≠ e.1 := fun h => YMFlow.Lib.Misc.tgt_ne e h.symm
  cases b <;> simp [Pv, endp, YMFlow.Lib.Misc.tgt_ne e, h0]

/-- The phase of a triangle: `Υ(a,b)Υ(b,c) = Υ(a,c)E(tri·t)`. -/
def tri (a b c : Dir → ℝ) : ℝ :=
  (1 / 2 : ℝ) * (a 0 + b 0) * (b 1 - a 1) + (1 / 2 : ℝ) * (b 0 + c 0) * (c 1 - b 1) -
    (1 / 2 : ℝ) * (a 0 + c 0) * (c 1 - a 1)

lemma Ups_mul_Ups (X : Lie N) (t : ℝ) (a b c : Dir → ℝ) :
    Upsilon X t a b * Upsilon X t b c =
      Ex X ((1 / 2 : ℝ) * (a 0 + c 0) * (c 1 - a 1) * t) * Ex X (tri a b c * t) := by
  rw [Upsilon_eq_Ex, Upsilon_eq_Ex, ← Ex_add, ← Ex_add]
  congr 1
  unfold tri; ring

lemma Ups_swap (X : Lie N) (t : ℝ) (a c : Dir → ℝ) :
    Ex X ((1 / 2 : ℝ) * (c 0 + a 0) * (a 1 - c 1) * t) = Ex X (-((1 / 2 : ℝ) * (a 0 + c 0) * (c 1 - a 1) * t)) := by
  congr 1; ring

/-- The configuration of a term of the ghost graph. -/
def gcfg (a d : Dir) (b' b : Bool) (v : Pt ℤ) (γ δ α₁ β₁ α₂ β₂ : LieIdx N) :
    (Dir × LieIdx N) × FLab N × GLab N × FLab N × GLab N × FLab N :=
  ((a, γ), ((v, d), δ), (endp (v, d) b, α₁), (((0 : Pt ℤ), a), β₁), (endp ((0 : Pt ℤ), a) b', α₂), ((v, d), β₂))

/-- **The loop as a trace** (at one `t`). -/
lemma loop_sum (N1 N2 G P Q : LieEnd N) :
    ∑ γ, ∑ δ, ∑ α₁, ∑ β₁, ∑ α₂, ∑ β₂, N1 α₁ β₁ * ((1 / 2 : ℝ) * (Cm N γ * P) β₁ α₂) * N2 α₂ β₂ *
        ((1 / 2 : ℝ) * (Cm N δ * Q) β₂ α₁) * G γ δ =
      (1 / 4 : ℝ) * ∑ γ, ∑ δ, G γ δ * Matrix.trace (Cm N γ * (P * N2) * Cm N δ * (Q * N1)) := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun γ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun δ _ => ?_
  set A := Cm N γ * P
  set B := Cm N δ * Q
  have e : Cm N γ * (P * N2) * Cm N δ * (Q * N1) = A * N2 * B * N1 := by
    simp only [A, B, Matrix.mul_assoc]
  rw [e, Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun β₁ _ => ?_
  refine Finset.sum_congr rfl fun α₁ _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun β₂ _ => ?_
  refine Finset.sum_congr rfl fun α₂ _ => ?_
  ring

lemma commute_frame' {S S' : Type} (X : Lie N) (dS : SiteData S) (dS' : SiteData S') (G : TKer N S S')
    (hG : G.CommColourX X) (t : ℝ) (s : S) (s' : S') : Commute (adMat X) (G.frame X dS dS' t s s') := by
  unfold TKer.frame
  refine Commute.mul_right ?_ (YMFlow.Lib.Torus.commute_eval hG t s s').symm
  rw [Upsilon_eq_Ex]
  exact commute_adMat_Ex X _

lemma commute_Ex_mul (X : Lie N) (r : ℝ) {A : LieEnd N} (h : Commute (adMat X) A) :
    Commute (adMat X) (Ex X r * A) := (commute_adMat_Ex X r).mul_right h

/-! ## Coefficients in `t` -/

lemma mk_line {S S' : Type} (X : Lie N) (dS : SiteData S) (dS' : SiteData S') (K : TKer N S S') (s : S) (s' : S')
    (α β : LieIdx N) :
    T3.mk (fun m => K m s s' α β) = tT (fun t => (Upsilon X t (dS.pos s) (dS'.pos s') * K.frame X dS dS' t s s') α β) := by
  rw [← YMFlow.Lib.Ward.tT_eval]
  congr 1
  funext t
  rw [eval_eq_frame X dS dS']

lemma cd_line {S S' : Type} (X : Lie N) (dS : SiteData S) (dS' : SiteData S') (K : TKer N S S') (s : S) (s' : S')
    (p q : Dir → ℝ) (α β : LieIdx N) :
    ContDiff ℝ 2 (fun t => (Upsilon X t p q * K.frame X dS dS' t s s') α β) := by
  simp only [Matrix.mul_apply]
  exact ContDiff.sum fun κ _ => (YMFlow.Lib.Ward.contDiff_Ups X _ _ _ _).mul (YMFlow.Lib.Ward.contDiff_frame X dS dS' K _ _ _ _)

lemma cd_vert (X : Lie N) (p q : Dir → ℝ) (γ β α : LieIdx N) :
    ContDiff ℝ 2 (fun t => (1 / 2 : ℝ) * (Cm N γ * Upsilon X t p q) β α) := by
  simp only [Matrix.mul_apply]
  exact contDiff_const.mul (ContDiff.sum fun κ _ => contDiff_const.mul (YMFlow.Lib.Ward.contDiff_Ups X _ _ _ _))

lemma mk_vert (X : Lie N) (e : Link ℤ) (b : Bool) (γ β α : LieIdx N) :
    T3.mk ((Dker X ![(e, γ)]).entFG (e, β) (endp e b, α)) =
      tT (fun t => (1 / 2 : ℝ) * (Cm N γ * Upsilon X t (midpt e) (ptR (endp e b))) β α) := by
  refine T3.ext fun n => ?_
  rw [T3.mk_apply, YMFlow.Lib.Taylor.Dker_eq]
  show taylorCoeff n _ = taylorCoeff n _
  congr 1
  funext t
  show YMFlow.Lib.Taylor.Gd X t (endp e b) (lieBasis N α) e β [(e, lieBasis N γ)] = _
  rw [Gd_one_P, if_pos rfl, inner_br_matAct, Pv_endp]

lemma tT_mul5 {f₁ f₂ f₃ f₄ f₅ : ℝ → ℝ} (h₁ : ContDiff ℝ 2 f₁) (h₂ : ContDiff ℝ 2 f₂) (h₃ : ContDiff ℝ 2 f₃)
    (h₄ : ContDiff ℝ 2 f₄) (h₅ : ContDiff ℝ 2 f₅) :
    tT f₁ * tT f₂ * tT f₃ * tT f₄ * tT f₅ = tT (fun t => f₁ t * f₂ t * f₃ t * f₄ t * f₅ t) := by
  rw [tT_mul (((h₁.mul h₂).mul h₃).mul h₄).contDiffAt h₅.contDiffAt,
    tT_mul ((h₁.mul h₂).mul h₃).contDiffAt h₄.contDiffAt, tT_mul (h₁.mul h₂).contDiffAt h₃.contDiffAt,
    tT_mul h₁.contDiffAt h₂.contDiffAt]

lemma tT_sum6 {ι : Type} [Fintype ι] {F : ι → ι → ι → ι → ι → ι → ℝ → ℝ}
    (h : ∀ a b c d e f, ContDiff ℝ 2 (F a b c d e f)) :
    ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ f, tT (F a b c d e f) = tT (fun t => ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ f, F a b c d e f t) := by
  have h2 : ∀ a b c d, ∑ e, ∑ f, tT (F a b c d e f) = tT (fun t => ∑ e, ∑ f, F a b c d e f t) :=
    fun a b c d => tT_dsum (h a b c d)
  simp only [h2]
  have h4 : ∀ a b, ∑ c, ∑ d, tT (fun t => ∑ e, ∑ f, F a b c d e f t) =
      tT (fun t => ∑ c, ∑ d, ∑ e, ∑ f, F a b c d e f t) :=
    fun a b => tT_dsum fun c d => ContDiff.sum fun e _ => ContDiff.sum fun f _ => h a b c d e f
  simp only [h4]
  exact tT_dsum fun a b => ContDiff.sum fun c _ => ContDiff.sum fun d _ => ContDiff.sum fun e _ =>
    ContDiff.sum fun f _ => h a b c d e f

/-- The loop function at `t` of a configuration: `¼Σ_{γε}F_{γε}Tr(ad_γ A₂ ad_ε A₁)`. -/
def gLoop (X : Lie N) (N₁ N₂ : TKer N (Pt ℤ) (Link ℤ)) (G : TKer N (Link ℤ) (Link ℤ)) (a d : Dir) (b' b : Bool)
    (v : Pt ℤ) (t : ℝ) : ℝ :=
  (1 / 4 : ℝ) * ∑ γ, ∑ ε, G.frame X linkSites linkSites t ((0 : Pt ℤ), a) (v, d) γ ε *
    Matrix.trace (Cm N γ * (Ex X (tri (midpt ((0 : Pt ℤ), a)) (ptR (endp ((0 : Pt ℤ), a) b')) (midpt (v, d)) * t) *
        N₂.frame X ptSites linkSites t (endp ((0 : Pt ℤ), a) b') (v, d)) * Cm N ε *
      (Ex X (tri (midpt (v, d)) (ptR (endp (v, d) b)) (midpt ((0 : Pt ℤ), a)) * t) *
        N₁.frame X ptSites linkSites t (endp (v, d) b) ((0 : Pt ℤ), a)))

/-- The colour condition under which the transports drop out of the loop: `N₂` and `G` commute with
`ad_X`, or `N₁` does. -/
def LoopRot (X : Lie N) (N₁ N₂ : TKer N (Pt ℤ) (Link ℤ)) (G : TKer N (Link ℤ) (Link ℤ)) : Prop :=
  (N₂.CommColourX X ∧ G.CommColourX X) ∨ N₁.CommColourX X

/-- **The colour sum of one configuration of the ghost graph.** -/
theorem gconfR (X : Lie N) (ψ : (Dir → ℝ) → ℝ) (N₁ N₂ : TKer N (Pt ℤ) (Link ℤ)) (G : TKer N (Link ℤ) (Link ℤ))
    (hR : LoopRot X N₁ N₂ G) (a d : Dir) (b' b : Bool) (v : Pt ℤ) (n : Fin 3) :
    ∑ γ, ∑ δ, ∑ α₁, ∑ β₁, ∑ α₂, ∑ β₂,
        (oneLatticeG X).ghostSummand ψ N₁.labGF N₂.labGF G.labFF n (gcfg a d b' b v γ δ α₁ β₁ α₂ β₂) =
      ψ (midpt ((0 : Pt ℤ), a) - midpt (v, d)) * tT (gLoop X N₁ N₂ G a d b' b v) n := by
  set i₀ : Link ℤ := ((0 : Pt ℤ), a)
  set j₀ : Link ℤ := (v, d)
  set x' := endp i₀ b'
  set x := endp j₀ b
  have e1 : ∀ γ δ α₁ β₁ α₂ β₂, (oneLatticeG X).ghostSummand ψ N₁.labGF N₂.labGF G.labFF n
      (gcfg a d b' b v γ δ α₁ β₁ α₂ β₂) = ψ (midpt i₀ - midpt j₀) *
      (tT (fun t => (Upsilon X t (ptR x) (midpt i₀) * N₁.frame X ptSites linkSites t x i₀) α₁ β₁) *
        tT (fun t => (1 / 2 : ℝ) * (Cm N γ * Upsilon X t (midpt i₀) (ptR x')) β₁ α₂) *
        tT (fun t => (Upsilon X t (ptR x') (midpt j₀) * N₂.frame X ptSites linkSites t x' j₀) α₂ β₂) *
        tT (fun t => (1 / 2 : ℝ) * (Cm N δ * Upsilon X t (midpt j₀) (ptR x)) β₂ α₁) *
        tT (fun t => (Upsilon X t (midpt i₀) (midpt j₀) * G.frame X linkSites linkSites t i₀ j₀) γ δ)) n :=
    fun γ δ α₁ β₁ α₂ β₂ => by
      have e0 : (oneLatticeG X).ghostSummand ψ N₁.labGF N₂.labGF G.labFF n (gcfg a d b' b v γ δ α₁ β₁ α₂ β₂) =
          ψ (midpt i₀ - midpt j₀) * (T3.mk (fun m => N₁ m x i₀ α₁ β₁) *
            T3.mk ((Dker X ![(i₀, γ)]).entFG (i₀, β₁) (endp i₀ b', α₂)) * T3.mk (fun m => N₂ m x' j₀ α₂ β₂) *
            T3.mk ((Dker X ![(j₀, δ)]).entFG (j₀, β₂) (endp j₀ b, α₁)) * T3.mk (fun m => G m i₀ j₀ γ δ)) n := by
        rw [← YMFlow.Lib.Ward.T3.coefProd_five]; rfl
      rw [e0, mk_vert, mk_vert, mk_line X ptSites linkSites N₁, mk_line X ptSites linkSites N₂,
        mk_line X linkSites linkSites G]
      rfl
  simp only [e1]
  simp only [← Finset.mul_sum, ← YMFlow.Lib.Ward.T3.finset_sum_apply]
  congr 1
  rw [show (∑ γ, ∑ δ, ∑ α₁, ∑ β₁, ∑ α₂, ∑ β₂,
      tT (fun t => (Upsilon X t (ptR x) (midpt i₀) * N₁.frame X ptSites linkSites t x i₀) α₁ β₁) *
        tT (fun t => (1 / 2 : ℝ) * (Cm N γ * Upsilon X t (midpt i₀) (ptR x')) β₁ α₂) *
        tT (fun t => (Upsilon X t (ptR x') (midpt j₀) * N₂.frame X ptSites linkSites t x' j₀) α₂ β₂) *
        tT (fun t => (1 / 2 : ℝ) * (Cm N δ * Upsilon X t (midpt j₀) (ptR x)) β₂ α₁) *
        tT (fun t => (Upsilon X t (midpt i₀) (midpt j₀) * G.frame X linkSites linkSites t i₀ j₀) γ δ)) =
      ∑ γ, ∑ δ, ∑ α₁, ∑ β₁, ∑ α₂, ∑ β₂, tT (fun t =>
        (Upsilon X t (ptR x) (midpt i₀) * N₁.frame X ptSites linkSites t x i₀) α₁ β₁ *
        ((1 / 2 : ℝ) * (Cm N γ * Upsilon X t (midpt i₀) (ptR x')) β₁ α₂) *
        (Upsilon X t (ptR x') (midpt j₀) * N₂.frame X ptSites linkSites t x' j₀) α₂ β₂ *
        ((1 / 2 : ℝ) * (Cm N δ * Upsilon X t (midpt j₀) (ptR x)) β₂ α₁) *
        (Upsilon X t (midpt i₀) (midpt j₀) * G.frame X linkSites linkSites t i₀ j₀) γ δ) from by
    simp only [tT_mul5 (cd_line _ _ _ _ _ _ _ _ _ _) (cd_vert _ _ _ _ _ _) (cd_line _ _ _ _ _ _ _ _ _ _)
      (cd_vert _ _ _ _ _ _) (cd_line _ _ _ _ _ _ _ _ _ _)]]
  rw [tT_sum6 fun γ δ α₁ β₁ α₂ β₂ => ((((cd_line _ _ _ _ _ _ _ _ _ _).mul (cd_vert _ _ _ _ _ _)).mul
    (cd_line _ _ _ _ _ _ _ _ _ _)).mul (cd_vert _ _ _ _ _ _)).mul (cd_line _ _ _ _ _ _ _ _ _ _)]
  congr 1
  funext t
  rw [loop_sum]
  unfold gLoop
  congr 1
  have eP : Upsilon X t (midpt i₀) (ptR x') * (Upsilon X t (ptR x') (midpt j₀) * N₂.frame X ptSites linkSites t x' j₀) =
      Ex X ((1 / 2 : ℝ) * (midpt i₀ 0 + midpt j₀ 0) * (midpt j₀ 1 - midpt i₀ 1) * t) *
        (Ex X (tri (midpt i₀) (ptR x') (midpt j₀) * t) * N₂.frame X ptSites linkSites t x' j₀) := by
    rw [← Matrix.mul_assoc, Ups_mul_Ups, Matrix.mul_assoc]
  have eQ : Upsilon X t (midpt j₀) (ptR x) * (Upsilon X t (ptR x) (midpt i₀) * N₁.frame X ptSites linkSites t x i₀) =
      Ex X (-((1 / 2 : ℝ) * (midpt i₀ 0 + midpt j₀ 0) * (midpt j₀ 1 - midpt i₀ 1) * t)) *
        (Ex X (tri (midpt j₀) (ptR x) (midpt i₀) * t) * N₁.frame X ptSites linkSites t x i₀) := by
    rw [← Matrix.mul_assoc, Ups_mul_Ups, Matrix.mul_assoc, Ups_swap]
  rw [eP, eQ, Upsilon_eq_Ex]
  rcases hR with ⟨h₂, hG⟩ | h₁
  · exact loop_rot X _ _ _ _ (commute_Ex_mul X _ (commute_frame' X _ _ N₂ h₂ t _ _))
      (commute_frame' X _ _ G hG t _ _)
  · exact loop_rot' X _ _ _ _ (commute_Ex_mul X _ (commute_frame' X _ _ N₁ h₁ t _ _))

end YMFlow.M3.Proofs.Annulus
