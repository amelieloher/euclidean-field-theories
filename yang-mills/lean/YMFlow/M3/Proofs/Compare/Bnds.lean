module

public import YMFlow.M3.Proofs.Compare.EdK

/-!
# l.compare: decay bounds of `𝒦` on the joint space and of `𝒟_f`
-/

public section

noncomputable section

namespace YMFlow.M3.Proofs.Compare

open YMFlow YMFlow.M3 YMFlow.Lib.Ward

variable {N : ℕ}

/-- `𝒦` on the joint space decays exponentially. -/
theorem bnd_Kj {ε : ℝ} (K : Construction N ε) {c₀ : ℝ} {Cj₀ : ℕ → ℝ} (W0 : LocalAction N c₀ Cj₀) (X : Lie N) :
    Bnd (jointLinkSites K.b) (jointLinkSites K.b) (jointKker K W0 X) := by
  have hb := YMFlow.Lib.Misc.K_b_pos K
  refine bnd_vok (X := X) (sok_jointLink hb) (finCell_jointLink hb) ?_
  have e : (fun (_ : Unit) (cfg : Fin 2 → JLab N) => tl (jointKker K W0 X).lab (cfg 0) (cfg 1)) =
      fun (_ : Unit) (cfg : Fin (1 + 1) → JLab N) => T3.mk (jointPhiVert K W0 X cfg) := by
    funext _ cfg
    have e2 : (![((cfg 0).1, (cfg 0).2), ((cfg 1).1, (cfg 1).2)] : Fin 2 → JLab N) = cfg := by
      funext r; fin_cases r <;> rfl
    show T3.mk (fun n => jointPhiVert K W0 X ![((cfg 0).1, (cfg 0).2), ((cfg 1).1, (cfg 1).2)] n) = _
    rw [e2]
  rw [e]
  exact vok_jointPhiVert K X W0 1

/-- `𝒟_f` decays exponentially (it has finite range). -/
theorem bnd_Df {ε : ℝ} (K : Construction N ε) (X : Lie N) :
    Bnd (fineLinkSites K.b) (finePtSites K.b) (Dker0 (fineX K.b X)) := by
  have hb := YMFlow.Lib.Misc.K_b_pos K
  obtain ⟨c, hc, C, hC, k, hV⟩ := (vok_jointDVert hb X 0).dec_unif (sok_jointSite hb) (finCell_jointSite hb)
  refine ⟨c, hc, C, hC, k, fun p q => ?_⟩
  have h1 := hV () ![.inl (.inl p.1), .inr q.1] ![p.2, q.2] 0 1
  have e : (fun r => ((![.inl (.inl p.1), .inr q.1] : Fin 2 → JSite) r, (![p.2, q.2] : Fin 2 → LieIdx N) r)) =
      (Fin.cons (.inl (.inl p.1), p.2) (Fin.cons (.inr q.1, q.2) fun r : Fin 0 =>
        ((.inl ((![] : Fin 0 → JLab N) r).1 : JSite), ((![] : Fin 0 → JLab N) r).2)) : Fin (0 + 2) → JSlot N) := by
    funext r; fin_cases r <;> rfl
  have e2 : T3.mk (jointDVert K.b X (Fin.cons (.inl (.inl p.1), p.2) (Fin.cons (.inr q.1, q.2) fun r : Fin 0 =>
        ((.inl ((![] : Fin 0 → JLab N) r).1 : JSite), ((![] : Fin 0 → JLab N) r).2)))) = tl (Dker0 (fineX K.b X)).lab p q := by
    refine T3.ext fun n => ?_
    rw [T3.mk_apply, jointDVert_cons X (.inl p.1) q.1 p.2 q.2 ![] n, YMFlow.Lib.Ward.jointDker_eq K X]
    rfl
  rw [e, e2, YMFlow.Lib.Misc.enorm4_sub_comm] at h1
  exact h1

end YMFlow.M3.Proofs.Compare
