module

public import YMFlow.M3.Proofs.Joint.PairP
public import YMFlow.M3.Proofs.Joint.Interp
public import YMFlow.M3.Proofs.Joint.Gap
public import YMFlow.M3.Statements.Joint
public import YMFlow.M3.Statements.Frames

/-!
# x.joint: the kernels of the joint construction

The main theorem: clauses (1)-(8) of `YMFlow.M3.Joint.Stmt`, assembled from the helpers of the folder `Joint`.
-/

public section

noncomputable section

namespace YMFlow.M3.Proofs.Joint

open YMFlow YMFlow.Lib.Ward

variable {N : ℕ} {ε : ℝ} (K : Construction N ε)

/-- What the used statements give for one flow and one `X`. -/
private structure Inp (q : ℕ) (Fd : M2.PertFlow K q) (cg : ℝ) (X : Lie N) : Prop where
  hX : ‖X‖ = 1
  hI : M2.Image.Stmt N ε K
  hCT : YMFlow.CombesThomas.Stmt
  hcg : 0 < cg
  hKD : (Kker (Fd.Winf 0).toLocalTerms (fineX K.b X)).mul (Dker0 (fineX K.b X)) = 0
  gap : GapAt K (Fd.Winf 0) X cg
  hess : ∃ c₀ : ℝ, 0 < c₀ ∧ M2.HessGe (hessExpZ K (Fd.Winf 0) 1 0) c₀
  two : TKernel.one - (qPrime K X).mul (Jop K (Fd.Winf 0) X) = Kcoarse (Fd.Winf 0) X

variable {K} {q : ℕ} {Fd : M2.PertFlow K q} {cg : ℝ} {X : Lie N}

private theorem Inp.gap7 (h : Inp K q Fd cg X) {J : JointData N} (hJ : J.ValidGap K (Fd.Winf 0) X) :
    YMFlow.Lib.Resolvent.Gap7 K (Fd.Winf 0) X J := by
  obtain ⟨c₀, hc₀, hH⟩ := h.hess
  have hS := gd_So K h.hCT hJ.1
  have hG := gd_Go K (Fd.Winf 0) h.hX h.hKD hJ.1 h.hCT h.hcg h.gap hJ.2.1
  exact ⟨h.hX, h.hKD, hJ, ⟨hS.1, hS.2, hG.1, hG.2⟩,
    clause7_v K (Fd.Winf 0) h.hI h.hX h.hKD hJ.1 hJ.2.1 hc₀ hH h.two⟩

/-- The summabilities of clause (8). -/
private theorem sums8 {J : JointData N} (h : YMFlow.Lib.Resolvent.Gap7 K (Fd.Winf 0) X J)
    (hF : IsFundSol (Fd.Winf 0).toLocalTerms X J.Gc J.Sc) {R : ℝ} (hR : 2 ≤ R) :
    (J.Gc R).MulSummable (XiC (J.Itil K X)).adj ∧
    (XiC (J.Itil K X)).MulSummable ((J.Gc R).mul (XiC (J.Itil K X)).adj) ∧
    (Itilde0 K X J.So J.Go J.I).MulSummable ((J.Sc R).mul (Dker0 X).adj) := by
  have hb := oneLeb K
  have hc := coarse_of K (Fd.Winf 0) hF hR
  have hx := (Gap7.xiC (h := h)).adj hb
  exact ⟨(hc.g.nn_gs hb hx).mulSummable, ((Gap7.xiC (h := h)).nn_gp hb (hc.g.mul_gs hb hx)).mulSummable,
    ((Gap7.i0 (h := h)).nn_gp hb hc.n).mulSummable⟩

/-- **x.joint.** -/
theorem proof : ∀ (N : ℕ) (ε : ℝ) (K : _root_.YMFlow.Construction N ε), (_root_.YMFlow.M3.Kernels.Stmt N ε K) →
    (_root_.YMFlow.M3.Scaling.Stmt N ε K) → (_root_.YMFlow.M3.Reproduction.Stmt N ε K) →
    (_root_.YMFlow.M3.Spin.Stmt N ε K) → (_root_.YMFlow.M2.Image.Stmt N ε K) →
    (_root_.YMFlow.M2.FixedField.Stmt N ε K) → (_root_.YMFlow.M2.CriticalField.Stmt N ε K) →
    (_root_.YMFlow.CombesThomas.Stmt) → _root_.YMFlow.M3.Joint.Stmt N ε K := by
  intro N ε K _ hSc _ hSpin hI hFix hCrit hCT q hq Fd
  have hq1 : 1 ≤ q := by omega
  obtain ⟨cg, hcg, h6⟩ := clause6 K hSpin hCrit q hq Fd
  refine ⟨cg, hcg, fun X hX => ?_⟩
  have h : Inp K q Fd cg X := ⟨hX, hI, hCT, hcg, hKD_of_spin K hSpin q hq1 Fd X hX, h6 X hX,
    exists_hessGe K hCrit q hq1 Fd, hFix.2 q hq1 Fd X hX⟩
  refine ⟨YMFlow.Lib.Resolvent.clause1 K (Fd.Winf 0) X hX, clause2 K X hX, ?_, fun So hS => ?_, exists_interp K X, h6 X hX,
    fun J hJ => ?_, fun J hJ R hR => ?_⟩
  · obtain ⟨S, hS, -⟩ := exists_So K hCT X
    exact ⟨S, hS⟩
  · obtain ⟨Go, hG, -⟩ := exists_Go K (Fd.Winf 0) hX h.hKD hS hCT hcg h.gap
    exact ⟨Go, hG⟩
  · have g := h.gap7 hJ
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, b1, b2, b3, b4, b5, b6, b7⟩ :=
      clause7_alg K (Fd.Winf 0) X hX h.hKD J hJ
    obtain ⟨c1, c2, c3, c4, c5, c6⟩ := clause7_sym (Fd.Winf 0) hX g.hm hJ.2.2 hJ.1 hJ.2.1
    exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, b1, b2, b3, c1, c2, c3, c4, c5, c6, b4, b5,
      b6.trans g.hv, b7⟩
  · have g := h.gap7 hJ.2
    have hf := ((hSc q hq1 Fd X hX.le K.b (oneLeb K)).1 J.Gc J.Sc hJ.1).1
    obtain ⟨d1, d2, d3, d4, d5⟩ := clause8_fin K X (J.Gf K.b (K.b * R)) (J.Sf K.b (K.b * R)) (J.Sc R) J.So hJ.2.2.2
    obtain ⟨s1, s2, s3⟩ := sums8 g hJ.1 hR
    exact ⟨d1, d2, s1, s2, d3, d4, d5, s3, pair_minus K (Fd.Winf 0) hX hJ.1 hf hR, (Gap7.pair_plus (h := g)) hJ.1 hR⟩

end YMFlow.M3.Proofs.Joint
