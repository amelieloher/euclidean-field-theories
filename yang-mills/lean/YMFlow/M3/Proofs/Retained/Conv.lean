module

public import YMFlow.M3.Proofs.Retained.Slot

/-!
# x.retained, stage A4: every sum of the statement converges absolutely

For each family of the statement its terms as a product in `T3` and the absolute summability over all labels at once (`sm_*`).
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.Retained

open YMFlow YMFlow.M3 YMFlow.M3.Retained YMFlow.Lib.Ward
open YMFlow.Lib.Graphs (sJ_inj sP_inj)

variable {N : ℕ} {ε : ℝ} {c₀ c₁ : ℝ} {Cj₀ Cj₁ : ℕ → ℝ} {K : Construction N ε} {X : Lie N} {J : JointData N}
  (W0 : LocalAction N c₀ Cj₀) (W1 : LocalAction N c₁ Cj₁) (H : HaarChart N) (h : Dec3 K X J)

include h

/-! ## The classical energy -/

theorem sm_cubic (a : Fin 3 → FLab N) : Sm fun i : Fin 3 → JLab N =>
    1 * T3.mk (xi K X J (i 0) (a 0)) * T3.mk (jointPhiVert K W0 X i) * T3.mk (xi K X J (i 1) (a 1)) * T3.mk (xi K X J (i 2) (a 2)) := by
  have hb := YMFlow.Lib.Misc.K_b_pos K
  have h1 := (anch_xi h (a 0) fun i : Fin 3 → JLab N => i 0).mul (.inr (.inr rfl)) (att_phi K X W0 (fun i => i) 0) ⟨0, rfl⟩
  have h2 := h1.mul (.inr ⟨1, rfl⟩) (att_xi h (fun i : Fin 3 → JLab N => i 1) (a 1)) rfl
  have h3 := h2.mul (.inl (.inr ⟨2, rfl⟩)) (att_xi h (fun i : Fin 3 → JLab N => i 2) (a 2)) rfl
  exact h3.sm hb (fun i r => Lib.Graphs.sJ (i r)) (fun i j q => funext fun r => sJ_inj (congrFun q r)) fun r => .inl (.inl (.inr ⟨r, rfl⟩))

theorem sm_quartic (a : Fin 4 → FLab N) : Sm fun i : Fin 4 → JLab N =>
    1 * T3.mk (xi K X J (i 0) (a 0)) * T3.mk (jointPhiVert K W0 X i) * T3.mk (xi K X J (i 1) (a 1)) * T3.mk (xi K X J (i 2) (a 2)) *
      T3.mk (xi K X J (i 3) (a 3)) := by
  have hb := YMFlow.Lib.Misc.K_b_pos K
  have h1 := (anch_xi h (a 0) fun i : Fin 4 → JLab N => i 0).mul (.inr (.inr rfl)) (att_phi K X W0 (fun i => i) 0) ⟨0, rfl⟩
  have h2 := h1.mul (.inr ⟨1, rfl⟩) (att_xi h (fun i : Fin 4 → JLab N => i 1) (a 1)) rfl
  have h3 := h2.mul (.inl (.inr ⟨2, rfl⟩)) (att_xi h (fun i : Fin 4 → JLab N => i 2) (a 2)) rfl
  have h4 := h3.mul (.inl (.inl (.inr ⟨3, rfl⟩))) (att_xi h (fun i : Fin 4 → JLab N => i 3) (a 3)) rfl
  exact h4.sm hb (fun i r => Lib.Graphs.sJ (i r)) (fun i j q => funext fun r => sJ_inj (congrFun q r)) fun r => .inl (.inl (.inl (.inr ⟨r, rfl⟩)))

theorem sm_pair (a : Fin 4 → FLab N) : Sm fun x : FLab N × FLab N × (Fin 4 → JLab N) =>
    1 * T3.mk (xi K X J (x.2.2 0) (a 0)) * T3.mk (jointPhiVert K W0 X ![fl x.1, x.2.2 0, x.2.2 1]) *
      T3.mk (xi K X J (x.2.2 1) (a 1)) * T3.mk (gG J x.1 x.2.1) * T3.mk (jointPhiVert K W0 X ![fl x.2.1, x.2.2 2, x.2.2 3]) *
      T3.mk (xi K X J (x.2.2 2) (a 2)) * T3.mk (xi K X J (x.2.2 3) (a 3)) := by
  have hb := YMFlow.Lib.Misc.K_b_pos K
  let I := FLab N × FLab N × (Fin 4 → JLab N)
  have h1 := (anch_xi h (a 0) fun x : I => x.2.2 0).mul (.inr (.inr rfl))
    (att_phi3 K X W0 (fun x : I => fl x.1) (fun x => x.2.2 0) (fun x => x.2.2 1) 1) ⟨1, rfl⟩
  have h2 := h1.mul (.inr ⟨2, rfl⟩) (att_xi h (fun x : I => x.2.2 1) (a 1)) rfl
  have h3 := h2.mul (.inl (.inr ⟨0, rfl⟩)) (att_G h (fun x : I => x.1) fun x => x.2.1) (.inl rfl)
  have h4 := h3.mul (.inr (.inr rfl)) (att_phi3 K X W0 (fun x : I => fl x.2.1) (fun x => x.2.2 2) (fun x => x.2.2 3) 0) ⟨0, rfl⟩
  have h5 := h4.mul (.inr ⟨1, rfl⟩) (att_xi h (fun x : I => x.2.2 2) (a 2)) rfl
  have h6 := h5.mul (.inl (.inr ⟨2, rfl⟩)) (att_xi h (fun x : I => x.2.2 3) (a 3)) rfl
  refine h6.sm hb (fun x => ![Lib.Graphs.sJ (fl x.1), Lib.Graphs.sJ (fl x.2.1), Lib.Graphs.sJ (x.2.2 0), Lib.Graphs.sJ (x.2.2 1), Lib.Graphs.sJ (x.2.2 2), Lib.Graphs.sJ (x.2.2 3)]) (fun x y q => ?_) ?_
  · exact Prod.ext (fl_inj (sJ_inj (congrFun q 0))) (Prod.ext (fl_inj (sJ_inj (congrFun q 1))) (funext (Fin.forall_fin_succ.2
      ⟨sJ_inj (congrFun q 2), Fin.forall_fin_succ.2 ⟨sJ_inj (congrFun q 3), Fin.forall_fin_two.2
        ⟨sJ_inj (congrFun q 4), sJ_inj (congrFun q 5)⟩⟩⟩)))
  · intro r
    fin_cases r
    · exact .inl (.inl (.inl (.inr (.inl rfl))))
    · exact .inl (.inl (.inr ⟨0, rfl⟩))
    · exact .inl (.inl (.inl (.inl (.inl (.inr ⟨1, rfl⟩)))))
    · exact .inl (.inl (.inl (.inl (.inl (.inr ⟨2, rfl⟩)))))
    · exact .inl (.inl (.inr ⟨1, rfl⟩))
    · exact .inl (.inl (.inr ⟨2, rfl⟩))

/-! ## The first derivative of the one-loop energy -/

theorem sm_oneW (e : FLab N) : Sm fun i : JLab N => 1 * T3.mk (xi K X J i e) * T3.mk (jointWVert K W1 H X ![i]) := by
  have hb := YMFlow.Lib.Misc.K_b_pos K
  have h1 := (anch_xi h e fun i : JLab N => i).mul (.inr (.inr rfl)) (att_W1 K X W1 H fun i => i) rfl
  exact h1.sm hb (M := 0) (fun i _ => Lib.Graphs.sJ i) (fun i j q => sJ_inj (congrFun q 0)) fun r => .inr rfl

theorem sm_oneLoop (e : FLab N) : Sm fun x : JLab N × FLab N × FLab N =>
    1 * T3.mk (xi K X J x.1 e) * T3.mk (jointPhiVert K W0 X ![x.1, fl x.2.2, fl x.2.1]) * T3.mk (gG J x.2.1 x.2.2) := by
  have hb := YMFlow.Lib.Misc.K_b_pos K
  let I := JLab N × FLab N × FLab N
  have h1 := (anch_xi h e fun x : I => x.1).mul (.inr (.inr rfl))
    (att_phi3 K X W0 (fun x : I => x.1) (fun x => fl x.2.2) (fun x => fl x.2.1) 0) ⟨0, rfl⟩
  have h2 := h1.mul (.inr ⟨2, rfl⟩) (att_G h (fun x : I => x.2.1) fun x => x.2.2) (.inl rfl)
  refine h2.sm hb (fun x => ![Lib.Graphs.sJ x.1, Lib.Graphs.sJ (fl x.2.1), Lib.Graphs.sJ (fl x.2.2)]) (fun x y q => ?_) ?_
  · exact Prod.ext (sJ_inj (congrFun q 0)) (Prod.ext (fl_inj (sJ_inj (congrFun q 1))) (fl_inj (sJ_inj (congrFun q 2))))
  · intro r
    fin_cases r
    · exact .inl (.inr ⟨0, rfl⟩)
    · exact .inr (.inl rfl)
    · exact .inr (.inr rfl)

include W0 in
theorem sm_oneGhost (e : FLab N) : Sm fun x : JLab N × GLab N × FLab N =>
    1 * T3.mk (xi K X J x.1 e) * T3.mk (dF K X ![x.1] x.2.2 x.2.1) * T3.mk (gN K X J x.2.1 x.2.2) := by
  have hb := YMFlow.Lib.Misc.K_b_pos K
  let I := JLab N × GLab N × FLab N
  have h1 := (anch_xi h e fun x : I => x.1).mul (.inr (.inr rfl)) (att_D1 K X (fun x : I => x.1) (fun x => x.2.2) (fun x => x.2.1) 2) ⟨2, rfl⟩
  have h2 := h1.mul (.inr ⟨1, rfl⟩) (att_N h W0 (fun x : I => x.2.1) fun x => x.2.2) (.inl rfl)
  refine h2.sm hb (fun x => ![Lib.Graphs.sJ x.1, Lib.Graphs.sP x.2.1, Lib.Graphs.sJ (fl x.2.2)]) (fun x y q => ?_) ?_
  · exact Prod.ext (sJ_inj (congrFun q 0)) (Prod.ext (sP_inj (congrFun q 1)) (fl_inj (sJ_inj (congrFun q 2))))
  · intro r
    fin_cases r
    · exact .inl (.inr ⟨2, rfl⟩)
    · exact .inr (.inl rfl)
    · exact .inr (.inr rfl)

end YMFlow.M3.Proofs.Retained
