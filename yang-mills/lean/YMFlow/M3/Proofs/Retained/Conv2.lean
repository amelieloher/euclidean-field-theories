module

public import YMFlow.M3.Proofs.Retained.Conv

/-!
# x.retained, stage A5: absolute convergence, the second derivative of the one-loop energy
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.Retained

open YMFlow YMFlow.M3 YMFlow.M3.Retained YMFlow.Lib.Ward
open YMFlow.Lib.Graphs (sJ_inj sP_inj)

variable {N : ℕ} {ε : ℝ} {c₀ c₁ : ℝ} {Cj₀ Cj₁ : ℕ → ℝ} {K : Construction N ε} {X : Lie N} {J : JointData N}
  (W0 : LocalAction N c₀ Cj₀) (W1 : LocalAction N c₁ Cj₁) (H : HaarChart N) (h : Dec3 K X J)

theorem jl2 {i j : Fin 2 → JLab N} (h0 : Lib.Graphs.sJ (i 0) = Lib.Graphs.sJ (j 0)) (h1 : Lib.Graphs.sJ (i 1) = Lib.Graphs.sJ (j 1)) : i = j :=
  funext (Fin.forall_fin_two.2 ⟨sJ_inj h0, sJ_inj h1⟩)

include h

theorem sm_twoW (a : Fin 2 → FLab N) : Sm fun i : Fin 2 → JLab N =>
    1 * T3.mk (xi K X J (i 0) (a 0)) * T3.mk (jointWVert K W1 H X i) * T3.mk (xi K X J (i 1) (a 1)) := by
  have hb := YMFlow.Lib.Misc.K_b_pos K
  have h1 := (anch_xi h (a 0) fun i : Fin 2 → JLab N => i 0).mul (.inr (.inr rfl)) (att_W K X W1 H (fun i => i) 0) ⟨0, rfl⟩
  have h2 := h1.mul (.inr ⟨1, rfl⟩) (att_xi h (fun i : Fin 2 → JLab N => i 1) (a 1)) rfl
  exact h2.sm hb (fun i r => Lib.Graphs.sJ (i r)) (fun i j q => funext fun r => sJ_inj (congrFun q r)) fun r => .inl (.inr ⟨r, rfl⟩)

include W0 in
theorem sm_twoGhost (a : Fin 2 → FLab N) : Sm fun x : (Fin 2 → JLab N) × GLab N × FLab N =>
    1 * T3.mk (xi K X J (x.1 0) (a 0)) * T3.mk (dF K X x.1 x.2.2 x.2.1) * T3.mk (gN K X J x.2.1 x.2.2) *
      T3.mk (xi K X J (x.1 1) (a 1)) := by
  have hb := YMFlow.Lib.Misc.K_b_pos K
  let I := (Fin 2 → JLab N) × GLab N × FLab N
  have h1 := (anch_xi h (a 0) fun x : I => x.1 0).mul (.inr (.inr rfl))
    (att_D2 K X (fun x : I => x.1) (fun x => x.2.2) (fun x => x.2.1) 2) ⟨2, rfl⟩
  have h2 := h1.mul (.inr ⟨1, rfl⟩) (att_N h W0 (fun x : I => x.2.1) fun x => x.2.2) (.inl rfl)
  have h3 := h2.mul (.inl (.inr ⟨3, rfl⟩)) (att_xi h (fun x : I => x.1 1) (a 1)) rfl
  refine h3.sm hb (fun x => ![Lib.Graphs.sJ (x.1 0), Lib.Graphs.sJ (x.1 1), Lib.Graphs.sP x.2.1, Lib.Graphs.sJ (fl x.2.2)]) (fun x y q => ?_) ?_
  · exact Prod.ext (jl2 (congrFun q 0) (congrFun q 1)) (Prod.ext (sP_inj (congrFun q 2)) (fl_inj (sJ_inj (congrFun q 3))))
  · intro r
    fin_cases r
    · exact .inl (.inl (.inr ⟨2, rfl⟩))
    · exact .inr rfl
    · exact .inl (.inr (.inl rfl))
    · exact .inl (.inr (.inr rfl))

include W0 in
theorem sm_twoGhostSq (a : Fin 2 → FLab N) : Sm fun x : (Fin 2 → JLab N) × GLab N × FLab N × GLab N × FLab N =>
    1 * T3.mk (xi K X J (x.1 0) (a 0)) * T3.mk (dF K X ![x.1 0] x.2.2.1 x.2.2.2.1) * T3.mk (gN K X J x.2.1 x.2.2.1) *
      T3.mk (gN K X J x.2.2.2.1 x.2.2.2.2) * T3.mk (dF K X ![x.1 1] x.2.2.2.2 x.2.1) * T3.mk (xi K X J (x.1 1) (a 1)) := by
  have hb := YMFlow.Lib.Misc.K_b_pos K
  let I := (Fin 2 → JLab N) × GLab N × FLab N × GLab N × FLab N
  have h1 := (anch_xi h (a 0) fun x : I => x.1 0).mul (.inr (.inr rfl))
    (att_D1 K X (fun x : I => x.1 0) (fun x => x.2.2.1) (fun x => x.2.2.2.1) 2) ⟨2, rfl⟩
  have h2 := h1.mul (.inr ⟨0, rfl⟩) (att_N' h W0 (fun x : I => x.2.1) fun x => x.2.2.1) (.inl rfl)
  have h3 := h2.mul (.inl (.inr ⟨1, rfl⟩)) (att_N h W0 (fun x : I => x.2.2.2.1) fun x => x.2.2.2.2) (.inl rfl)
  have h4 := h3.mul (.inr (.inr rfl)) (att_D1 K X (fun x : I => x.1 1) (fun x => x.2.2.2.2) (fun x => x.2.1) 0) ⟨0, rfl⟩
  have h5 := h4.mul (.inr ⟨2, rfl⟩) (att_xi h (fun x : I => x.1 1) (a 1)) rfl
  refine h5.sm hb (fun x => ![Lib.Graphs.sJ (x.1 0), Lib.Graphs.sJ (x.1 1), Lib.Graphs.sP x.2.1, Lib.Graphs.sJ (fl x.2.2.1), Lib.Graphs.sP x.2.2.2.1, Lib.Graphs.sJ (fl x.2.2.2.2)]) (fun x y q => ?_) ?_
  · exact Prod.ext (jl2 (congrFun q 0) (congrFun q 1)) (Prod.ext (sP_inj (congrFun q 2)) (Prod.ext (fl_inj (sJ_inj (congrFun q 3)))
      (Prod.ext (sP_inj (congrFun q 4)) (fl_inj (sJ_inj (congrFun q 5))))))
  · intro r
    fin_cases r
    · exact .inl (.inl (.inl (.inl (.inr ⟨2, rfl⟩))))
    · exact .inr rfl
    · exact .inl (.inr ⟨1, rfl⟩)
    · exact .inl (.inl (.inl (.inr (.inl rfl))))
    · exact .inl (.inl (.inr (.inl rfl)))
    · exact .inl (.inl (.inr (.inr rfl)))

theorem sm_twoQuartic (a : Fin 2 → FLab N) : Sm fun x : (Fin 2 → JLab N) × FLab N × FLab N =>
    1 * T3.mk (xi K X J (x.1 0) (a 0)) * T3.mk (jointPhiVert K W0 X ![x.1 0, x.1 1, fl x.2.1, fl x.2.2]) *
      T3.mk (gG J x.2.1 x.2.2) * T3.mk (xi K X J (x.1 1) (a 1)) := by
  have hb := YMFlow.Lib.Misc.K_b_pos K
  let I := (Fin 2 → JLab N) × FLab N × FLab N
  have h1 := (anch_xi h (a 0) fun x : I => x.1 0).mul (.inr (.inr rfl))
    (att_phi4 K X W0 (fun x : I => x.1 0) (fun x => x.1 1) (fun x => fl x.2.1) (fun x => fl x.2.2) 0) ⟨0, rfl⟩
  have h2 := h1.mul (.inr ⟨2, rfl⟩) (att_G h (fun x : I => x.2.1) fun x => x.2.2) (.inl rfl)
  have h3 := h2.mul (.inl (.inr ⟨1, rfl⟩)) (att_xi h (fun x : I => x.1 1) (a 1)) rfl
  refine h3.sm hb (fun x => ![Lib.Graphs.sJ (x.1 0), Lib.Graphs.sJ (x.1 1), Lib.Graphs.sJ (fl x.2.1), Lib.Graphs.sJ (fl x.2.2)]) (fun x y q => ?_) ?_
  · exact Prod.ext (jl2 (congrFun q 0) (congrFun q 1)) (Prod.ext (fl_inj (sJ_inj (congrFun q 2))) (fl_inj (sJ_inj (congrFun q 3))))
  · intro r
    fin_cases r
    · exact .inl (.inl (.inr ⟨0, rfl⟩))
    · exact .inr rfl
    · exact .inl (.inr (.inl rfl))
    · exact .inl (.inr (.inr rfl))

theorem sm_twoLoop (a : Fin 2 → FLab N) : Sm fun x : (Fin 2 → JLab N) × (Fin 4 → FLab N) =>
    1 * T3.mk (xi K X J (x.1 0) (a 0)) * T3.mk (jointPhiVert K W0 X ![x.1 0, fl (x.2 1), fl (x.2 2)]) *
      T3.mk (gG J (x.2 0) (x.2 1)) * T3.mk (gG J (x.2 2) (x.2 3)) *
      T3.mk (jointPhiVert K W0 X ![x.1 1, fl (x.2 3), fl (x.2 0)]) * T3.mk (xi K X J (x.1 1) (a 1)) := by
  have hb := YMFlow.Lib.Misc.K_b_pos K
  let I := (Fin 2 → JLab N) × (Fin 4 → FLab N)
  have h1 := (anch_xi h (a 0) fun x : I => x.1 0).mul (.inr (.inr rfl))
    (att_phi3 K X W0 (fun x : I => x.1 0) (fun x => fl (x.2 1)) (fun x => fl (x.2 2)) 0) ⟨0, rfl⟩
  have h2 := h1.mul (.inr ⟨1, rfl⟩) (att_G' h (fun x : I => x.2 0) fun x => x.2 1) (.inl rfl)
  have h3 := h2.mul (.inl (.inr ⟨2, rfl⟩)) (att_G h (fun x : I => x.2 2) fun x => x.2 3) (.inl rfl)
  have h4 := h3.mul (.inr (.inr rfl)) (att_phi3 K X W0 (fun x : I => x.1 1) (fun x => fl (x.2 3)) (fun x => fl (x.2 0)) 1) ⟨1, rfl⟩
  have h5 := h4.mul (.inr ⟨0, rfl⟩) (att_xi h (fun x : I => x.1 1) (a 1)) rfl
  refine h5.sm hb (fun x => ![Lib.Graphs.sJ (x.1 0), Lib.Graphs.sJ (x.1 1), Lib.Graphs.sJ (fl (x.2 0)), Lib.Graphs.sJ (fl (x.2 1)), Lib.Graphs.sJ (fl (x.2 2)), Lib.Graphs.sJ (fl (x.2 3))]) (fun x y q => ?_) ?_
  · exact Prod.ext (jl2 (congrFun q 0) (congrFun q 1)) (funext (Fin.forall_fin_succ.2 ⟨fl_inj (sJ_inj (congrFun q 2)),
      Fin.forall_fin_succ.2 ⟨fl_inj (sJ_inj (congrFun q 3)), Fin.forall_fin_two.2
        ⟨fl_inj (sJ_inj (congrFun q 4)), fl_inj (sJ_inj (congrFun q 5))⟩⟩⟩))
  · intro r
    fin_cases r
    · exact .inl (.inl (.inl (.inl (.inr ⟨0, rfl⟩))))
    · exact .inr rfl
    · exact .inl (.inr ⟨2, rfl⟩)
    · exact .inl (.inl (.inl (.inr (.inl rfl))))
    · exact .inl (.inl (.inr (.inl rfl)))
    · exact .inl (.inl (.inr (.inr rfl)))

theorem sm_tadW (a : Fin 2 → FLab N) : Sm fun x : FLab N × FLab N × (Fin 2 → JLab N) =>
    1 * T3.mk (xi K X J (x.2.2 0) (a 0)) * T3.mk (jointPhiVert K W0 X ![fl x.2.1, x.2.2 0, x.2.2 1]) * T3.mk (gG J x.1 x.2.1) *
      T3.mk (jointWVert K W1 H X ![fl x.1]) * T3.mk (xi K X J (x.2.2 1) (a 1)) := by
  have hb := YMFlow.Lib.Misc.K_b_pos K
  let I := FLab N × FLab N × (Fin 2 → JLab N)
  have h1 := (anch_xi h (a 0) fun x : I => x.2.2 0).mul (.inr (.inr rfl))
    (att_phi3 K X W0 (fun x : I => fl x.2.1) (fun x => x.2.2 0) (fun x => x.2.2 1) 1) ⟨1, rfl⟩
  have h2 := h1.mul (.inr ⟨0, rfl⟩) (att_G' h (fun x : I => x.1) fun x => x.2.1) (.inl rfl)
  have h3 := h2.mul (.inr (.inr rfl)) (att_W1 K X W1 H fun x : I => fl x.1) rfl
  have h4 := h3.mul (.inl (.inl (.inr ⟨2, rfl⟩))) (att_xi h (fun x : I => x.2.2 1) (a 1)) rfl
  refine h4.sm hb (fun x => ![Lib.Graphs.sJ (fl x.1), Lib.Graphs.sJ (fl x.2.1), Lib.Graphs.sJ (x.2.2 0), Lib.Graphs.sJ (x.2.2 1)]) (fun x y q => ?_) ?_
  · exact Prod.ext (fl_inj (sJ_inj (congrFun q 0))) (Prod.ext (fl_inj (sJ_inj (congrFun q 1))) (jl2 (congrFun q 2) (congrFun q 3)))
  · intro r
    fin_cases r
    · exact .inl (.inr rfl)
    · exact .inl (.inl (.inr (.inl rfl)))
    · exact .inl (.inl (.inl (.inr ⟨1, rfl⟩)))
    · exact .inr rfl

theorem sm_tadGhost (a : Fin 2 → FLab N) : Sm fun x : FLab N × FLab N × (Fin 2 → JLab N) × GLab N × FLab N =>
    1 * T3.mk (xi K X J (x.2.2.1 0) (a 0)) * T3.mk (jointPhiVert K W0 X ![fl x.2.1, x.2.2.1 0, x.2.2.1 1]) * T3.mk (gG J x.1 x.2.1) *
      T3.mk (dF K X ![fl x.1] x.2.2.2.2 x.2.2.2.1) * T3.mk (gN K X J x.2.2.2.1 x.2.2.2.2) * T3.mk (xi K X J (x.2.2.1 1) (a 1)) := by
  have hb := YMFlow.Lib.Misc.K_b_pos K
  let I := FLab N × FLab N × (Fin 2 → JLab N) × GLab N × FLab N
  have h1 := (anch_xi h (a 0) fun x : I => x.2.2.1 0).mul (.inr (.inr rfl))
    (att_phi3 K X W0 (fun x : I => fl x.2.1) (fun x => x.2.2.1 0) (fun x => x.2.2.1 1) 1) ⟨1, rfl⟩
  have h2 := h1.mul (.inr ⟨0, rfl⟩) (att_G' h (fun x : I => x.1) fun x => x.2.1) (.inl rfl)
  have h3 := h2.mul (.inr (.inr rfl)) (att_D1 K X (fun x : I => fl x.1) (fun x => x.2.2.2.2) (fun x => x.2.2.2.1) 2) ⟨2, rfl⟩
  have h4 := h3.mul (.inr ⟨1, rfl⟩) (att_N h W0 (fun x : I => x.2.2.2.1) fun x => x.2.2.2.2) (.inl rfl)
  have h5 := h4.mul (.inl (.inl (.inl (.inr ⟨2, rfl⟩)))) (att_xi h (fun x : I => x.2.2.1 1) (a 1)) rfl
  refine h5.sm hb (fun x => ![Lib.Graphs.sJ (fl x.1), Lib.Graphs.sJ (fl x.2.1), Lib.Graphs.sJ (x.2.2.1 0), Lib.Graphs.sJ (x.2.2.1 1), Lib.Graphs.sP x.2.2.2.1, Lib.Graphs.sJ (fl x.2.2.2.2)]) (fun x y q => ?_) ?_
  · exact Prod.ext (fl_inj (sJ_inj (congrFun q 0))) (Prod.ext (fl_inj (sJ_inj (congrFun q 1))) (Prod.ext (jl2 (congrFun q 2) (congrFun q 3))
      (Prod.ext (sP_inj (congrFun q 4)) (fl_inj (sJ_inj (congrFun q 5))))))
  · intro r
    fin_cases r
    · exact .inl (.inl (.inr ⟨2, rfl⟩))
    · exact .inl (.inl (.inl (.inr (.inl rfl))))
    · exact .inl (.inl (.inl (.inl (.inr ⟨1, rfl⟩))))
    · exact .inr rfl
    · exact .inl (.inr (.inl rfl))
    · exact .inl (.inr (.inr rfl))

theorem sm_tadLoop (a : Fin 2 → FLab N) : Sm fun x : FLab N × FLab N × (Fin 2 → JLab N) × FLab N × FLab N =>
    1 * T3.mk (xi K X J (x.2.2.1 0) (a 0)) * T3.mk (jointPhiVert K W0 X ![fl x.2.1, x.2.2.1 0, x.2.2.1 1]) * T3.mk (gG J x.1 x.2.1) *
      T3.mk (jointPhiVert K W0 X ![fl x.1, fl x.2.2.2.2, fl x.2.2.2.1]) * T3.mk (gG J x.2.2.2.1 x.2.2.2.2) *
      T3.mk (xi K X J (x.2.2.1 1) (a 1)) := by
  have hb := YMFlow.Lib.Misc.K_b_pos K
  let I := FLab N × FLab N × (Fin 2 → JLab N) × FLab N × FLab N
  have h1 := (anch_xi h (a 0) fun x : I => x.2.2.1 0).mul (.inr (.inr rfl))
    (att_phi3 K X W0 (fun x : I => fl x.2.1) (fun x => x.2.2.1 0) (fun x => x.2.2.1 1) 1) ⟨1, rfl⟩
  have h2 := h1.mul (.inr ⟨0, rfl⟩) (att_G' h (fun x : I => x.1) fun x => x.2.1) (.inl rfl)
  have h3 := h2.mul (.inr (.inr rfl)) (att_phi3 K X W0 (fun x : I => fl x.1) (fun x => fl x.2.2.2.2) (fun x => fl x.2.2.2.1) 0) ⟨0, rfl⟩
  have h4 := h3.mul (.inr ⟨2, rfl⟩) (att_G h (fun x : I => x.2.2.2.1) fun x => x.2.2.2.2) (.inl rfl)
  have h5 := h4.mul (.inl (.inl (.inl (.inr ⟨2, rfl⟩)))) (att_xi h (fun x : I => x.2.2.1 1) (a 1)) rfl
  refine h5.sm hb (fun x => ![Lib.Graphs.sJ (fl x.1), Lib.Graphs.sJ (fl x.2.1), Lib.Graphs.sJ (x.2.2.1 0), Lib.Graphs.sJ (x.2.2.1 1), Lib.Graphs.sJ (fl x.2.2.2.1), Lib.Graphs.sJ (fl x.2.2.2.2)]) (fun x y q => ?_) ?_
  · exact Prod.ext (fl_inj (sJ_inj (congrFun q 0))) (Prod.ext (fl_inj (sJ_inj (congrFun q 1))) (Prod.ext (jl2 (congrFun q 2) (congrFun q 3))
      (Prod.ext (fl_inj (sJ_inj (congrFun q 4))) (fl_inj (sJ_inj (congrFun q 5))))))
  · intro r
    fin_cases r
    · exact .inl (.inl (.inr ⟨0, rfl⟩))
    · exact .inl (.inl (.inl (.inr (.inl rfl))))
    · exact .inl (.inl (.inl (.inl (.inr ⟨1, rfl⟩))))
    · exact .inr rfl
    · exact .inl (.inr (.inl rfl))
    · exact .inl (.inr (.inr rfl))

end YMFlow.M3.Proofs.Retained
