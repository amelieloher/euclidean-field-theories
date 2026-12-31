module

public import YMFlow.M3.Proofs.Ends.NineCell
public import YMFlow.M3.Proofs.Ends.JVert
public import YMFlow.Lib.Ward.RV10

/-!
# l.ends, helper: the cubic vertex summed against constant fields vanishes (B:544-547, B:632)

`cell3_zero`: the cancellation (c) of l.generator at the third derivative of `Φ`, in the form used for the nine-slot vertices.
-/

public section

noncomputable section

namespace YMFlow.M3.Proofs.Ends

open YMFlow YMFlow.M3 YMFlow.M3.TwoVertices YMFlow.Lib.Ward

variable {N : ℕ} {ε : ℝ} {K : Construction N ε} {X : Lie N} {c₀ : ℝ} {Cj₀ : ℕ → ℝ}

theorem cell3_zero (W0 : LocalAction N c₀ Cj₀) (v : Fin 3 → Option Dir → Lie N) :
    cell3 K.b (phV K X W0 : (Fin 3 → JLab N) → T3) v 0 = 0 := by
  have hb := YMFlow.Lib.Misc.K_b_pos K
  have hS := stOk_joint (N := N) hb
  have hV : Vx X (jointLinkSites K.b) (phV K X W0 : (Fin 3 → JLab N) → T3) := phV_vx W0 2
  let D : (Fin 3 → JLab N) → T3 := fun i => z0 (phV K X W0 i) * ∏ r, (lv K.b (v r) (i r) • (1 : T3))
  have eD : ∀ i, D i = (∏ r, lv K.b (v r) (i r)) • z0 (phV K X W0 i) := fun i => by
    show z0 _ * ∏ r, _ = _
    rw [prod_smT, Finset.prod_const_one, mTs, mul_one]
  choose B hB hl using fun r => lv_le hb (v r)
  have sV : Sc (jCellPt K.b) (0 : Fin 3) (phV K X W0 : (Fin 3 → JLab N) → T3) := by
    obtain ⟨c, hc, M, A, hA, h⟩ := hV.fd
    exact sc_of_fd hS.ok hS.fc hS.cell hc hA h 0
  have sD : Sc (jCellPt K.b) (0 : Fin 3) D := Sm.of_le (Summable.mul_left (∏ r, B r) sV) fun g => by
    rw [eD, n3_smul, Finset.abs_prod]
    exact mul_le_mul (Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun r _ => hl r _) (n3_z0 _) (n3_nonneg _) (Finset.prod_nonneg fun r _ => hB r)
  have h := cellSum0_jointPhiVert (k := 0) K X W0 (by decide) (p := fun _ => 1) (fun _ _ => rfl) (fun _ => rfl) v
  let κ : {g : Fin 3 → JLab N // jCellPt K.b (g 0).1 = 0} → Fin 3 → JSlot N := fun g r => (.inl (g.1 r).1, (g.1 r).2)
  have hκ : Function.Injective κ := fun g g' e => Subtype.ext (funext fun r =>
    Prod.ext (Sum.inl_injective (Prod.ext_iff.1 (congrFun e r)).1) (Prod.ext_iff.1 (congrFun e r)).2)
  unfold cell3
  rw [cs_eq]
  refine (T3.tsum_apply (Sm.summable sD) (n := 0)).trans (Eq.trans ?_ h)
  unfold cellSum0
  rw [← hκ.tsum_eq fun c hc => ?_]
  · refine tsum_congr fun g => ?_
    have h0 : sCellPt K.b ((κ g) 0).1 = 0 := g.2
    show D g.1 0 = if sCellPt K.b ((κ g) 0).1 = 0 then _ else 0
    rw [if_pos h0, eD, T3.smul_apply, z0_apply]
    have e1 : extS (T := JSite) Sum.inl (jointPhiVert K W0 X (l := 3)) (κ g) = jointPhiVert K W0 X g.1 :=
      extS_apply Sum.inl_injective (jointPhiVert K W0 X (l := 3)) (fun r => (g.1 r).1) fun r => (g.1 r).2
    show _ = 1 * extS (T := JSite) Sum.inl (jointPhiVert K W0 X (l := 3)) (κ g) 0 * ∏ a : Fin 3, lv K.b (v a) (g.1 a)
    rw [e1, one_mul, mul_comm]
    rfl
  · by_contra q
    refine hc ?_
    show (if sCellPt K.b (c 0).1 = 0 then _ else 0) = (0 : ℝ)
    split_ifs with h0
    · have e1 : extS (T := JSite) Sum.inl (jointPhiVert K W0 X (l := 3)) c = 0 := extS_off _ fun ⟨s, hs⟩ =>
        q ⟨⟨fun r => (s r, (c r).2), by
          show jCellPt K.b (s 0) = 0
          have : sCellPt K.b (.inl (s 0)) = 0 := by rw [hs 0]; exact h0
          exact this⟩, funext fun r => Prod.ext (hs r) rfl⟩
      show 1 * extS (T := JSite) Sum.inl (jointPhiVert K W0 X (l := 3)) c 0 * _ = 0
      rw [e1]
      show 1 * 0 * _ = (0 : ℝ)
      rw [mul_zero, zero_mul]
    · rfl

end YMFlow.M3.Proofs.Ends
