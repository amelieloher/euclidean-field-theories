module

public import YMFlow.M3.Proofs.Slow.I0
public import YMFlow.M3.Proofs.Slow.Symb
public import YMFlow.M3.Statements.Joint
public import YMFlow.M2.Statements.Flow

/-!
# l.slow (Lemma B.4, B:451-468): the slow fields

At `t = 0` the kernels `Q'`, `Ĩ`, `b⁻²Ĩ*` reproduce the affine fields and `Ĩ₀` the affine functions (helpers QAff,
Itil, Adj, I0); the moments of order zero and one of their rows are those of the identity, which gives the symbols up
to `O(|k|²)` (helper Symb). x.joint (7) gives the equations of `Ĩ` and `Ĩ₀`; l.flowseries is not needed (the moments of
`𝒦_f` come from the flow `Fd` itself, helper Kf).
-/

public section

noncomputable section

namespace YMFlow.M3.Proofs.Slow

open YMFlow YMFlow.M3

variable {N : ℕ} {ε : ℝ}

private theorem ind_mul (r : ℝ) (P : Prop) [Decidable P] : (if P then r else 0) = r * (if P then 1 else 0) := by
  split_ifs <;> simp

private theorem abs_ind_le' (r : ℝ) (P : Prop) [Decidable P] : |(if P then r else 0)| ≤ |r| := by
  split_ifs <;> simp

private theorem Q_symbol (K : Construction N ε) (X : Lie N) :
    EqModK2 (fun k (f : Link ℤ × Dir) => symbolAt linkSites (fineLinkSites K.b) (QprimeKer K X)
        (fun e => if e.2 = f.2 then (K.b : ℝ)⁻¹ else 0) k f.1)
      (fun _ f => if f.1.2 = f.2 then 1 else 0) := by
  have hm := moments_of_rep (Q0_RB K X) 1 (K.b : ℝ)⁻¹ Prod.snd Prod.snd
    (fun c d => funext fun f => app_Q0_affine K X c d f)
  refine eqModK2_of_moments linkSites (fineLinkSites K.b) (QprimeKer K X) Prod.fst
    (fun π e => if e.2 = π.2 then (K.b : ℝ)⁻¹ else 0)
    (fun π => ((1 : ℝ) * (if π.1.2 = π.2 then 1 else 0)) • (1 : LieEnd N))
    (fun π => if π.1.2 = π.2 then 1 else 0) (Q0_RB K X) |(K.b : ℝ)⁻¹| (abs_nonneg _)
    (fun π e => abs_ind_le' _ _) (fun π => ?_) (fun π k => ?_) (fun π α β => ?_)
  · simp only [ind_mul (K.b : ℝ)⁻¹]; exact (hm π.1 π.2).1
  · simp only [ind_mul (K.b : ℝ)⁻¹]; exact (hm π.1 π.2).2 k
  · split_ifs <;> simp [Matrix.one_apply, apply_ite (fun r : ℝ => (r : ℂ))]

private theorem Itil_symbol (K : Construction N ε) {It : TKer N (Link ℤ) (Link ℤ)}
    (hIt : Lib.Resolvent.RB (fineLinkSites K.b).pos linkSites.pos (It 0))
    (hrep : ∀ c d, Lib.Resolvent.app (It 0) (affineField linkSites.pos (fun _ => 1) Prod.snd c d) =
      affineField (fineLinkSites K.b).pos (fun _ => (K.b : ℝ)⁻¹) Prod.snd c d) :
    EqModK2 (fun k (p : Link ℤ × Dir) => symbolAt (fineLinkSites K.b) linkSites It
        (fun f => if f.2 = p.2 then 1 else 0) k p.1)
      (fun _ p => if p.1.2 = p.2 then ((K.b : ℂ)⁻¹) • (1 : Matrix (LieIdx N) (LieIdx N) ℂ) else 0) := by
  have hm := moments_of_rep hIt (K.b : ℝ)⁻¹ 1 Prod.snd Prod.snd hrep
  refine eqModK2_of_moments (fineLinkSites K.b) linkSites It Prod.fst
    (fun π f => if f.2 = π.2 then 1 else 0)
    (fun π => ((K.b : ℝ)⁻¹ * (if π.1.2 = π.2 then 1 else 0)) • (1 : LieEnd N))
    (fun π => if π.1.2 = π.2 then ((K.b : ℂ)⁻¹) • (1 : Matrix (LieIdx N) (LieIdx N) ℂ) else 0) hIt 1 zero_le_one
    (fun π e => (abs_ind_le' 1 _).trans (by simp)) (fun π => ?_) (fun π k => ?_) (fun π α β => ?_)
  · simpa only [one_mul] using (hm π.1 π.2).1
  · simpa only [one_mul] using (hm π.1 π.2).2 k
  · split_ifs <;> simp [Matrix.one_apply, apply_ite (fun r : ℝ => (r : ℂ))]

private theorem I0_symbol (K : Construction N ε) {I0 : TKer N (Pt ℤ) (Pt ℤ)}
    (hI0 : Lib.Resolvent.RB (finePtSites K.b).pos ptSites.pos (I0 0))
    (hrep : ∀ c d, Lib.Resolvent.app (I0 0) (affineFun ptSites.pos c d) = affineFun (finePtSites K.b).pos c d) :
    EqModK2 (fun k x => symbolAt (finePtSites K.b) ptSites I0 (fun _ => 1) k x) (fun _ _ => 1) := by
  have hm := moments_of_repFun hI0 hrep
  refine eqModK2_of_moments (finePtSites K.b) ptSites I0 id (fun _ _ => 1) (fun _ => (1 : LieEnd N))
    (fun _ => 1) hI0 1 zero_le_one (fun _ _ => by simp) (fun π => ?_) (fun π k => ?_) (fun π α β => ?_)
  · simp only [one_smul]; exact (hm π).1
  · simp only [one_mul]; exact (hm π).2 k
  · simp [Matrix.one_apply, apply_ite (fun r : ℝ => (r : ℂ))]

theorem proof : ∀ (N : ℕ) (ε : ℝ) (K : _root_.YMFlow.Construction N ε), (_root_.YMFlow.M3.Joint.Stmt N ε K) →
    (_root_.YMFlow.M2.FlowSeries.Stmt N ε K) → _root_.YMFlow.M3.Slow.Stmt N ε K := by
  intro N ε K hJoint _ q hq Fd X hX J hJ
  obtain ⟨cg, -, hall⟩ := hJoint q hq Fd
  obtain ⟨-, -, -, -, -, -, h7, -⟩ := hall X hX
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, h1, h2, -, -, -, hXC, -, -, hI0d, hcz, hDI, -, -⟩ := h7 J hJ
  obtain ⟨hS, hG, hI⟩ := hJ
  set It := J.Itil K X
  set I0 := Itilde0 K X J.So J.Go J.I
  have hQ := Q0_RB K X
  have hIt : Lib.Resolvent.RB (fineLinkSites K.b).pos linkSites.pos (It 0) := Itilde_RB K (Fd.Winf 0) X hS hG hI
  have hI0 : Lib.Resolvent.RB (finePtSites K.b).pos ptSites.pos (I0 0) := RB_of_expDecay hI0d count_ptSites
  have hrep : ∀ c d, Lib.Resolvent.app (It 0) (affineField linkSites.pos (fun _ => 1) Prod.snd c d) =
      affineField (fineLinkSites K.b).pos (fun _ => (K.b : ℝ)⁻¹) Prod.snd c d :=
    Itil_app_affine K Fd hX J ⟨hS, hG, hI⟩ h1 h2
  have hrep0 : ∀ c d, Lib.Resolvent.app (I0 0) (affineFun ptSites.pos c d) = affineFun (finePtSites K.b).pos c d :=
    I0_app_affine K X hIt hrep hI0 hcz hDI
  have hT : ∀ u e f, It 0 (e.1 + coarseZ K.b u, e.2) (f.1 + u, f.2) = It 0 e f := It_trans hXC
  have hm := moments_of_rep hIt (K.b : ℝ)⁻¹ 1 Prod.snd Prod.snd hrep
  have hadj : Lib.Resolvent.RB linkSites.pos (fineLinkSites K.b).pos ((((K.b : ℝ) ^ 2)⁻¹ • It.adj) 0) :=
    (RB.smul (adj_RB K hIt hT)) _
  refine ⟨symbolSummable_of_RB _ hQ _ 1 (fun _ => by simp),
    symbolSummable_of_RB _ hIt _ 1 (fun _ => by simp), symbolSummable_of_RB _ hI0 _ 1 (fun _ => by simp),
    Q_symbol K X, Itil_symbol K hIt hrep, I0_symbol K hI0 hrep0, Q_reproduces K X,
    fun c d => mapsAtZero_of hIt (Lib.Resolvent.lin_affineField _ _ _ c d) (hrep c d),
    fun c d => mapsAtZero_of hadj (Lib.Resolvent.lin_affineField _ _ _ c d)
      (adj_rep K hIt hT (fun e j => (hm e j).1) (fun e j k => (hm e j).2 k) c d),
    fun c d => mapsAtZero_of hI0 (lin_affineFun _ c d) (hrep0 c d)⟩

end YMFlow.M3.Proofs.Slow
