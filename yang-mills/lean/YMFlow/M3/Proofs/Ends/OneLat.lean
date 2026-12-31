module

public import YMFlow.M3.Proofs.Ends.PlusMat
public import YMFlow.M3.Proofs.Ends.EnergyShift
public import YMFlow.Lib.Ward.RV3
public import YMFlow.Lib.Ward.RV5
public import YMFlow.Lib.Ward.RV7

/-!
# l.ends, helper: the functional of one lattice as a sum per cell

`one_fun`: `ℱ_R(𝒢,𝒩)` on one lattice is the sum `low` of the graphs of the first line and the cubic graph, plus the ghosts `oneGh`. `low_shift`: a multiple of
`𝒦` in the second derivative of `𝒲` does not change the order `t²`.
-/

public section

noncomputable section

namespace YMFlow.M3.Proofs.Ends

open YMFlow YMFlow.M3 YMFlow.Lib.Ward

variable {N : ℕ} {X : Lie N}

/-! ## The ghosts of one lattice -/

/-- A kernel on the fine labels as a kernel on the joint labels. -/
private def toJ (M : GLab N → FLab N → T3) (φ : GLab N) (k : JLab N) : T3 := match k with
  | (.inl e, α) => M φ (e, α)
  | (.inr _, _) => 0

private theorem fineX_one (X : Lie N) : fineX 1 X = X := by simp [fineX]

theorem ghSm_one (X : Lie N) (M : GLab N → FLab N → T3) : GhSm (oD2 X) (oD1 X) M where
  two x := by
    have h := (ghSm (X := X) one_pos (toJ M)).two fun r => Lib.Graphs.jl (x r)
    have i : Function.Injective fun p : GLab N × FLab N => (p.1, Lib.Graphs.jl p.2) := fun p q e => Prod.ext (Prod.ext_iff.1 e).1 (fl_inj' (Prod.ext_iff.1 e).2)
    refine (h.comp_inj i).congr fun p => congrArg n3 ?_
    show M p.1 p.2 * jD2 1 X (fun r => Lib.Graphs.jl (x r)) (Lib.Graphs.jl p.2) p.1 = _
    rw [jD2_fl, fineX_one]
  one x := by
    have h := (ghSm (X := X) one_pos (toJ M)).one fun r => Lib.Graphs.jl (x r)
    have i : Function.Injective fun p : GLab N × FLab N × GLab N × FLab N => (p.1, Lib.Graphs.jl p.2.1, p.2.2.1, Lib.Graphs.jl p.2.2.2) := fun p q e => by
      obtain ⟨e1, e2⟩ := Prod.ext_iff.1 e
      obtain ⟨e2, e3⟩ := Prod.ext_iff.1 e2
      obtain ⟨e3, e4⟩ := Prod.ext_iff.1 e3
      exact Prod.ext e1 (Prod.ext (fl_inj' e2) (Prod.ext e3 (fl_inj' e4)))
    refine (h.comp_inj i).congr fun p => congrArg n3 ?_
    show M p.1 p.2.1 * jD1 1 X (Lib.Graphs.jl (x 0)) (Lib.Graphs.jl p.2.1) p.2.2.1 * (M p.2.2.1 p.2.2.2 * jD1 1 X (Lib.Graphs.jl (x 1)) (Lib.Graphs.jl p.2.2.2) p.1) = _
    rw [jD1_fl, jD1_fl, fineX_one]

/-! ## The vertices of one lattice -/

variable {c₀ c₁ : ℝ} {Cj₀ Cj₁ : ℕ → ℝ} (W0 : LocalTerms N c₀ Cj₀) (W1 : LocalTerms N c₁ Cj₁) (H : HaarChart N)

@[expose] def oV (X : Lie N) (x : Fin 3 → FLab N) : T3 := T3.mk (phiVert W0 X x)
@[expose] def oQ (X : Lie N) (x : Fin 2 ⊕ Fin 2 → FLab N) : T3 := T3.mk (phiVert W0 X ![x (.inl 0), x (.inl 1), x (.inr 0), x (.inr 1)])
@[expose] def oK (X : Lie N) (x : Fin 2 → FLab N) : T3 := T3.mk (phiVert W0 X x)
@[expose] def oW (X : Lie N) (x : Fin 2 → FLab N) : T3 := T3.mk (calWVert W1 H X x)

theorem oK_vx : Vx X linkSites (oK W0 X) := Vx.of_vok (V := fun _ => oK W0 X) (vok_phiVert W0 X 1) sok_link finCell_link
theorem oW_vx : Vx X linkSites (oW W1 H X) := Vx.of_vok (V := fun _ => oW W1 H X) (vok_calWVert X H W1 1) sok_link finCell_link

variable {G : TKer N (Link ℤ) (Link ℤ)} {Nk : TKer N (Pt ℤ) (Link ℤ)}

theorem ln_symm {T : Type} {F : TKer N T T} (h : ∀ n e e', F n e' e = (F n e e').transpose) (a b : T × LieIdx N) : ln F.lab ![a, b] = ln F.lab ![b, a] :=
  T3.ext fun n => congrFun (congrFun (h n b.1 a.1) a.2) b.2

/-- **The functional of one lattice.** -/
theorem one_fun {χ : ℝ → ℝ} {R : ℝ} (hP : IsPair W0 X G Nk) (hA : (oneLattice W0 W1 H X).AbsConv G.labFF Nk.labGF (chiR χ R)) (n : Fin 3) :
    functionalF W0 W1 H X χ R G Nk n =
      (low (fun e : Link ℤ => e.1) (oV W0 X) (oQ W0 X) (oW W1 H X) (psi3 linkSites χ R) (ln G.lab)) n + (oneGh X χ R G Nk) n := by
  have h := (func_cs (Sp := oneLattice W0 W1 H X) (dS := linkSites) cellMap_one hA (ghSm_one X _) (ln_symm hP.1) (ψ' := psi3 linkSites χ R)
    (ψ₂ := psi2 linkSites χ R) (fun _ => rfl) (fun _ => rfl) fun _ => rfl).2 n
  refine h.trans ?_
  have key : ∀ a b c : T3, (a + b + c) n = a n + (b + c) n := fun a b c => by simp only [T3.add_apply, add_assoc]
  exact key _ _ _

/-- **The shift of `𝒲''` by a multiple of `𝒦`.** -/
theorem low_shift (hP : IsPair W0 X G Nk) (α : ℝ) (V : (Fin 3 → FLab N) → T3) (V' : (Fin 2 ⊕ Fin 2 → FLab N) → T3) (ψ : (Fin 3 ⊕ Fin 3 → Link ℤ) → ℝ) :
    (low (fun e : Link ℤ => e.1) V V' (fun x => oW W1 H X x + α • oK W0 X x) ψ (ln G.lab)) 2 =
      (low (fun e : Link ℤ => e.1) V V' (oW W1 H X) ψ (ln G.lab)) 2 := by
  have tG : Tp X linkSites (ln G.lab) := ker_tp sok_link hP.2.1 hP.2.2.1 hP.2.2.2.2.1
  have kW := oW_vx (X := X) W1 H
  have kK := oK_vx (X := X) W0
  have e1 : qd (fun e : Link ℤ => e.1) (fun x => oW W1 H X x + α • oK W0 X x) (ln G.lab) =
      qd (fun e : Link ℤ => e.1) (oW W1 H X) (ln G.lab) + α • qd (fun e : Link ℤ => e.1) (oK W0 X) (ln G.lab) := by
    rw [qd_add stOk_link kW (kK.const α) tG, qd_const stOk_link kK tG]
  have e2 : (qd (fun e : Link ℤ => e.1) (oK W0 X) (ln G.lab)) 2 = 0 :=
    (sum_w (Sp := { toLoopPhi := oneLatticePhi W0 X, wV := fun _ _ is n => phiVert W0 X is n }) (G := G.lab) cellMap_one (ln_symm hP.1)
      ((Dn.of kK tG).sc stOk_link 0) 2).symm.trans (trace_KG_two hP).2
  unfold low
  rw [e1]
  simp only [T3.add_apply, T3.smul_apply, e2, mul_zero, add_zero]

end YMFlow.M3.Proofs.Ends
