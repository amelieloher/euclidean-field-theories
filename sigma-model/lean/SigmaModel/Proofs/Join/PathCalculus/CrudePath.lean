module

public import SigmaModel.Proofs.Join.PathCalculus.ShortArcs
public import SigmaModel.Proofs.Join.PathCalculus.BoxBounds

/-!
# JoinCrudePath (L4, P2:L4088–4089, L4370–4372)
Simultaneous shortest arcs with the crude bound of two per incident bond.
-/

public section

namespace SigmaModel

open Compact JoinPathCalculus

theorem JoinCrudePath.proof : JoinCrudePath.Stmt := by
  intro l p hp o Q hQ q q' hqq
  have h := JoinShortArcs.proof p Q (ball o l)
    (by rcases hp with h | h; exacts [Or.inl h, Or.inr (by omega)])
    hQ q q' Real.pi Real.pi_pos.le hqq
    (fun x _ => InnerProductGeometry.angle_le_pi _ _)
  obtain ⟨hd, f, f0, f1, hf, ha, hE⟩ := h
  refine ⟨hd, f, f0, f1, hf, ha, ?_⟩
  intro t ht
  have hcard : ((ball o l).card : ℝ) ≤ (2 * (l : ℝ) + 1) ^ 2 := by
    exact_mod_cast ball_card_le o l
  have he := hE t ht
  rw [min_eq_left (by linarith [Real.pi_gt_three])] at he
  linarith [le_max_left (energyOn 1 Q q) (energyOn 1 Q q')]

end SigmaModel
