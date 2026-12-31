module

public import YMFlow.M3.Statements.Joint
public import YMFlow.M3.Proofs.Generator.Fin
public import YMFlow.M3.Proofs.Generator.StepN

/-!
# l.generator (B:656-711)

The two pairs of the joint space differ by the gauge variation of a kernel `ℳ₁` of the class `O₁`, which is `𝓘₀ℳ_c` up to
`O₀`. The equations `𝒟_cM + M*𝒟_c* = -βδ𝒢β*`, `M𝒦_c = ℛδ𝒩Ξ_c` on the coarse lattice are solved by the orders in `t`
(`solve`); `ℳ₁` is then given by the algebra of the joint construction (`reduce`).
-/

public section

namespace YMFlow.M3.Proofs.Generator

open YMFlow YMFlow.M3 YMFlow.Lib.Ward

theorem proof : ∀ (N : ℕ) (ε : ℝ) (K : _root_.YMFlow.Construction N ε), (_root_.YMFlow.M3.Kernels.Stmt N ε K) →
    (_root_.YMFlow.M3.Slow.Stmt N ε K) → (_root_.YMFlow.M3.Compositions.Stmt N) → (_root_.YMFlow.M3.Ends.Stmt N ε K) →
    (_root_.YMFlow.M3.Joint.Stmt N ε K) → (_root_.YMFlow.M3.Scaling.Stmt N ε K) → (_root_.YMFlow.M3.Extension.Stmt) →
    _root_.YMFlow.M3.Generator.Stmt N ε K := by
  intro N ε K _ hSl hC _ hJo hS _ q hq Fd X hX J hV
  have hb : 1 ≤ K.b := (fact_b K).1
  have P := mk_PF hJo hS hq hX hV
  have l := P.lf
  obtain ⟨cg, -, hj⟩ := hJo q hq Fd
  obtain ⟨⟨-, hKj⟩, -⟩ := hj X hX
  obtain ⟨M, rM, hM⟩ := solve hC hX hb (mk_CK hX hV) (mk_CP hS hq hX hV) (mk_St hJo hC hSl hS hq hX hV)
  have r1 := rep_M1 hJo hC hSl hS hq hX hV rM
  have rc := rep_Mc hJo hC hS hq hX hV rM
  refine ⟨(cls_Gm hJo hC hSl hS hq hX hV).toClass, (cls_Gp hJo hC hSl hS hq hX hV).toClass, (cls_Nm hC hS hq hX hV).toClass,
    (cls_Np hJo hC hS hq hX hV).toClass, fun R => M1K K X J (dG K X J R) (dN K X J R) (M R), fun R hR => ?_, r1.toClass,
    fun R => McK K X J (dN K X J R) (M R), fun R hR => (nn_lg (jk_Iz hb).lt (rc.gt hR)).mulSummable, rc.toClass,
    (rep_diff hJo hC hSl hS hq hX hV rM).toClass⟩
  obtain ⟨i1, e1, e2⟩ := hM R hR
  obtain ⟨p, p'⟩ := mk_pairs hJo hq hX hV hR
  obtain ⟨-, g1, e3, e4⟩ := reduce P p p' (rM.gt hR) e2 e1
  have hKb : jointKker K (Fd.Winf 0) X = Kb K (Fd.Winf 0) X := hKj
  rw [hKb, jointDker_eq]
  exact ⟨⟨(r1.comm R hR).1, (r1.comm R hR).2, inv_M1 hJo hS hq hX hV hR i1, poly_of_gg g1⟩, (nn_lg l.Dj g1).mulSummable,
    (nn_gl g1.adj l.Dj.adj).mulSummable, (nn_gl g1 l.Kj).mulSummable, e3, e4⟩

end YMFlow.M3.Proofs.Generator
