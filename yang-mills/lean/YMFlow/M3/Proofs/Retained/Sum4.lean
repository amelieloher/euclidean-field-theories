module

public import YMFlow.M3.Proofs.Retained.Sum3

/-!
# x.retained, stage C4: the one-loop energy

`sum_one`: the sums of (W1) are `½E1` at a column of `Ξ_c`. `sum_two`: the sums of (W2) are `½T2` at two columns.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.Retained

open YMFlow YMFlow.M3 YMFlow.M3.Retained YMFlow.Lib.Ward VX

variable {N : ℕ} {ε : ℝ} {K : Construction N ε} {c₀ c₁ : ℝ} {Cj₀ Cj₁ : ℕ → ℝ} {W0 : LocalAction N c₀ Cj₀} {W1 : LocalAction N c₁ Cj₁}
  {H : HaarChart N} {X : Lie N} {J : JointData N} (D : Dat K W0 W1 H X J)

/-- The lines `𝒟∘⁺` with internal rows. -/
def Mi (K : Construction N ε) (X : Lie N) (J : JointData N) : {ψ : GLab N // inn K.b ψ} → FLab N → T3 := fun ψ a => tl (DcircPlus K X J.So).lab ψ.1 a

include D

theorem W1_0 (i : JLab N) : T3.mk (jointWVert K W1 H X ![i]) = 0 := D.j.loc.W1_zero i

theorem sum_oneW (e : FLab N) : sT (oneW K W1 H X J e) = 0 :=
  (tsum_congr fun i => T3.ext fun m => (T3.coefProd_two _ _ m).trans (congrArg (fun z : T3 => z m)
    (by rw [W1_0 D i, mul_zero]))).trans tsum_zero

theorem sum_tadW (a : Fin 2 → FLab N) : sT (tadW K W0 W1 H X J a) = 0 :=
  (tsum_congr fun x => T3.ext fun m => (T3.coefProd_five _ _ _ _ _ m).trans (congrArg (fun z : T3 => z m)
    (by rw [W1_0 D (fl x.1)]; ring))).trans tsum_zero

theorem sum_oneLoop (e : FLab N) : sT (oneLoop K W0 X J e) =
    tr (mm (tl J.Go.lab) (rF fl (Sx (vJS K W0 W1 H X) (xc K X J e)))) := by
  refine Eq.trans (tsum_congr fun x => ?_) (trG D.j.loc (D.on e).vd D.lp.G_ll)
  refine T3.ext fun m => (T3.coefProd_three _ _ _ m).trans (congrArg (fun z : T3 => z m) ?_)
  exact mul_assoc _ _ _

theorem sum_oneGhost (e : FLab N) : sT (oneGhost K X J e) =
    tr (mm (Mi K X J) (rH fl (inn K.b) (Ex (vJS K W0 W1 H X) (xc K X J e)))) := by
  refine Eq.trans (tsum_congr fun x => ?_) (trM D.j.loc (D.on e).vd D.nl D.n0)
  refine T3.ext fun m => (T3.coefProd_three _ _ _ m).trans (congrArg (fun z : T3 => z m) ?_)
  exact mul_assoc _ _ _

/-- **The first derivative of the one-loop energy.** -/
theorem sum_one (e : FLab N) : sT (oneW K W1 H X J e) - sT (oneGhost K X J e) + (1 / 2 : ℝ) • sT (oneLoop K W0 X J e) =
    (1 / 2 : ℝ) • E1 (vJS K W0 W1 H X) fl (inn K.b) (tl J.Go.lab) (Mi K X J) (xc K X J e) := by
  rw [sum_oneW D, sum_oneGhost D, sum_oneLoop D]
  unfold E1
  module

theorem phi2 (i : Fin 2 → JLab N) : (vJS K W0 W1 H X).W2 (i 0) (i 1) = T3.mk (jointWVert K W1 H X i) := by
  have := D
  exact congrArg (fun i => T3.mk (jointWVert K W1 H X i)) ((eq2 (JLab N)).symm_apply_apply i)

theorem dF2 (i : Fin 2 → JLab N) (k : FLab N) (φ : GLab N) : (vJS K W0 W1 H X).D2 (i 0) (i 1) (fl k) φ = T3.mk (dF K X i k φ) := by
  have := D
  exact congrArg (fun i => T3.mk (dF K X i k φ)) ((eq2 (JLab N)).symm_apply_apply i)

variable (a : Fin 2 → FLab N)

theorem sum_twoW : sT (twoW K W1 H X J a) = pr (mv (vJS K W0 W1 H X).W2 (xc K X J (a 0))) (xc K X J (a 1)) := by
  have s : Sm fun i => T3.mk (twoW K W1 H X J a i) := Sm.of_abs fun n => (cv_twoW W1 H D.d a n).1
  obtain ⟨s1, e1⟩ := via (eq2 (JLab N)) (g := fun p => xc K X J (a 0) p.1 * (vJS K W0 W1 H X).W2 p.1 p.2 * xc K X J (a 1) p.2) s fun i => by
    refine T3.ext fun m => (T3.coefProd_three _ _ _ m).trans (congrArg (fun z : T3 => z m) ?_)
    show _ = xc K X J (a 0) (i 0) * (vJS K W0 W1 H X).W2 (i 0) (i 1) * xc K X J (a 1) (i 1)
    rw [phi2 D]; unfold xc; simp only [← mk_xi]; ring
  exact e1.trans (trW D.j.loc (D.on _).vd s1)

theorem sum_twoGhost : sT (twoGhost K X J a) =
    tr (mm (Mi K X J) (rH fl (inn K.b) (E2x (vJS K W0 W1 H X) (xc K X J (a 0)) (xc K X J (a 1))))) := by
  have s : Sm fun i => T3.mk (twoGhost K X J a i) := Sm.of_abs fun n => (cv_twoGhost W0 D.d a n).1
  obtain ⟨-, e1⟩ := via ((eq2 (JLab N)).prodCongr (Equiv.refl (GLab N × FLab N))) (g := fun p => ox (xc K X J (a 0)) (xc K X J (a 1)) p.1 *
    (tl (DcircPlus K X J.So).lab p.2.1 p.2.2 * (vJS K W0 W1 H X).D2 p.1.1 p.1.2 (fl p.2.2) p.2.1)) s fun x => by
    refine T3.ext fun m => (T3.coefProd_four _ _ _ _ m).trans (congrArg (fun z : T3 => z m) ?_)
    show _ = xc K X J (a 0) (x.1 0) * xc K X J (a 1) (x.1 1) * (T3.mk (gN K X J x.2.1 x.2.2) *
      (vJS K W0 W1 H X).D2 (x.1 0) (x.1 1) (fl x.2.2) x.2.1)
    rw [dF2 D]; unfold xc; simp only [← mk_xi]; ring
  exact e1.trans (trE2 D.j.loc (D.on _).vd (D.on _).vd D.nl D.n0)

theorem sum_twoQuartic : sT (twoQuartic K W0 X J a) =
    tr (mm (tl J.Go.lab) (rF fl (Vx (vJS K W0 W1 H X) (xc K X J (a 0)) (xc K X J (a 1))))) := by
  have s : Sm fun i => T3.mk (twoQuartic K W0 X J a i) := Sm.of_abs fun n => (cv_twoQuartic W0 D.d a n).1
  obtain ⟨-, e1⟩ := via ((eq2 (JLab N)).prodCongr (Equiv.refl (FLab N × FLab N))) (g := fun p => ox (xc K X J (a 0)) (xc K X J (a 1)) p.1 *
    (tl J.Go.lab p.2.1 p.2.2 * (vJS K W0 W1 H X).V4 p.1.1 p.1.2 (fl p.2.2) (fl p.2.1))) s fun x => by
    refine T3.ext fun m => (T3.coefProd_four _ _ _ _ m).trans (congrArg (fun z : T3 => z m) ?_)
    show _ = xc K X J (a 0) (x.1 0) * xc K X J (a 1) (x.1 1) * (T3.mk (gG J x.2.1 x.2.2) *
      (vJS K W0 W1 H X).V4 (x.1 0) (x.1 1) (fl x.2.2) (fl x.2.1))
    rw [D.j.loc.ok.V_symm]
    show _ = xc K X J (a 0) (x.1 0) * xc K X J (a 1) (x.1 1) * (T3.mk (gG J x.2.1 x.2.2) *
      T3.mk (jointPhiVert K W0 X ![x.1 0, x.1 1, fl x.2.1, fl x.2.2]))
    unfold xc; simp only [← mk_xi]; ring
  exact e1.trans (trV D.j.loc (D.on _).vd (D.on _).vd D.lp.G_ll)

theorem sum_twoLoop : sT (twoLoop K W0 X J a) = tr (mm (mm (mm (tl J.Go.lab) (rF fl (Sx (vJS K W0 W1 H X) (xc K X J (a 0))))) (tl J.Go.lab))
    (rF fl (Sx (vJS K W0 W1 H X) (xc K X J (a 1))))) := by
  have s : Sm fun i => T3.mk (twoLoop K W0 X J a i) := Sm.of_abs fun n => (cv_twoLoop W0 D.d a n).1
  obtain ⟨s1, e1⟩ := via (eqL (FLab N) (JLab N)) (g := fun p => (tl J.Go.lab p.1.1 p.2.2.1 * (tl J.Go.lab p.2.1 p.1.2)) *
      ((xc K X J (a 0) p.2.2.2.1 * (vJS K W0 W1 H X).S p.2.2.2.1 (fl p.2.2.1) (fl p.2.1)) *
        (xc K X J (a 1) p.2.2.2.2 * (vJS K W0 W1 H X).S p.2.2.2.2 (fl p.1.2) (fl p.1.1)))) s fun x => by
    refine T3.ext fun m => (coefProd_six _ _ _ _ _ _ m).trans (congrArg (fun z : T3 => z m) ?_)
    show _ = (T3.mk (gG J (x.2 0) (x.2 1)) * T3.mk (gG J (x.2 2) (x.2 3))) *
      ((xc K X J (a 0) (x.1 0) * T3.mk (jointPhiVert K W0 X ![x.1 0, fl (x.2 1), fl (x.2 2)])) *
        (xc K X J (a 1) (x.1 1) * T3.mk (jointPhiVert K W0 X ![x.1 1, fl (x.2 3), fl (x.2 0)])))
    unfold xc; simp only [← mk_xi]; ring
  exact e1.trans (trSS D.j.loc (D.on _).vd (D.on _).vd D.lp.G_ll s1)

theorem sum_twoGhostSq : sT (twoGhostSq K X J a) = tr (mm (mm (mm (Mi K X J) (rH fl (inn K.b) (Ex (vJS K W0 W1 H X) (xc K X J (a 0)))))
    (Mi K X J)) (rH fl (inn K.b) (Ex (vJS K W0 W1 H X) (xc K X J (a 1))))) := by
  have s : Sm fun i => T3.mk (twoGhostSq K X J a i) := Sm.of_abs fun n => (cv_twoGhostSq W0 D.d a n).1
  obtain ⟨s1, e1⟩ := via (eqG (FLab N) (GLab N) (JLab N)) (g := fun p => (tl (DcircPlus K X J.So).lab p.1.1 p.2.2.1 *
      (tl (DcircPlus K X J.So).lab p.2.1 p.1.2)) * ((xc K X J (a 0) p.2.2.2.1 * (vJS K W0 W1 H X).D1 p.2.2.2.1 (fl p.2.2.1) p.2.1) *
        (xc K X J (a 1) p.2.2.2.2 * (vJS K W0 W1 H X).D1 p.2.2.2.2 (fl p.1.2) p.1.1))) s fun x => by
    refine T3.ext fun m => (coefProd_six _ _ _ _ _ _ m).trans (congrArg (fun z : T3 => z m) ?_)
    show _ = (T3.mk (gN K X J x.2.1 x.2.2.1) * T3.mk (gN K X J x.2.2.2.1 x.2.2.2.2)) *
      ((xc K X J (a 0) (x.1 0) * T3.mk (dF K X ![x.1 0] x.2.2.1 x.2.2.2.1)) *
        (xc K X J (a 1) (x.1 1) * T3.mk (dF K X ![x.1 1] x.2.2.2.2 x.2.1)))
    unfold xc; simp only [← mk_xi]; ring
  exact e1.trans (trEE D.j.loc (D.on _).vd (D.on _).vd D.nl D.n0 s1)

/-- The second-order vector of the two columns. -/
def zX (K : Construction N ε) (W0 : LocalAction N c₀ Cj₀) (W1 : LocalAction N c₁ Cj₁) (H : HaarChart N) (X : Lie N) (J : JointData N)
    (a : Fin 2 → FLab N) : JLab N → T3 := zG (vJS K W0 W1 H X) fl (tl J.Go.lab) (xc K X J (a 0)) (xc K X J (a 1))

theorem sum_tadLoop : sT (tadLoop K W0 X J a) = -tr (mm (tl J.Go.lab) (rF fl (Sx (vJS K W0 W1 H X) (zX K W0 W1 H X J a)))) := by
  have s : Sm fun i => T3.mk (tadLoop K W0 X J a i) := Sm.of_abs fun n => (cv_tadLoop W0 D.d a n).1
  obtain ⟨s1, e1⟩ := via (eqT (FLab N) (FLab N) (FLab N) (JLab N)) (g := fun p => (tl J.Go.lab p.2.1.1 p.2.1.2 *
      (vJS K W0 W1 H X).S (fl p.1) (fl p.2.1.2) (fl p.2.1.1)) * (tl J.Go.lab p.1 p.2.2.1 * (xc K X J (a 0) p.2.2.2.1 *
        (xc K X J (a 1) p.2.2.2.2 * (vJS K W0 W1 H X).S p.2.2.2.1 p.2.2.2.2 (fl p.2.2.1))))) s fun x => by
    refine T3.ext fun m => (coefProd_six _ _ _ _ _ _ m).trans (congrArg (fun z : T3 => z m) ?_)
    rw [S_rot D (x.2.2.1 0) (x.2.2.1 1) (fl x.2.1)]
    show _ = (T3.mk (gG J x.2.2.2.1 x.2.2.2.2) * T3.mk (jointPhiVert K W0 X ![fl x.1, fl x.2.2.2.2, fl x.2.2.2.1])) *
      (T3.mk (gG J x.1 x.2.1) * (xc K X J (a 0) (x.2.2.1 0) * (xc K X J (a 1) (x.2.2.1 1) *
        (vJS K W0 W1 H X).S (x.2.2.1 0) (x.2.2.1 1) (fl x.2.1))))
    unfold xc; simp only [← mk_xi]; ring
  exact e1.trans (tdG D.j.loc (D.on _).vd (D.on _).vd D.lp.G_ll s1)

theorem sum_tadGhost : sT (tadGhost K W0 X J a) =
    -tr (mm (Mi K X J) (rH fl (inn K.b) (Ex (vJS K W0 W1 H X) (zX K W0 W1 H X J a)))) := by
  have s : Sm fun i => T3.mk (tadGhost K W0 X J a i) := Sm.of_abs fun n => (cv_tadGhost W0 D.d a n).1
  obtain ⟨s1, e1⟩ := via (eqT (FLab N) (GLab N) (FLab N) (JLab N)) (g := fun p => (tl (DcircPlus K X J.So).lab p.2.1.1 p.2.1.2 *
      (vJS K W0 W1 H X).D1 (fl p.1) (fl p.2.1.2) p.2.1.1) * (tl J.Go.lab p.1 p.2.2.1 * (xc K X J (a 0) p.2.2.2.1 *
        (xc K X J (a 1) p.2.2.2.2 * (vJS K W0 W1 H X).S p.2.2.2.1 p.2.2.2.2 (fl p.2.2.1))))) s fun x => by
    refine T3.ext fun m => (coefProd_six _ _ _ _ _ _ m).trans (congrArg (fun z : T3 => z m) ?_)
    rw [S_rot D]
    show _ = (T3.mk (gN K X J x.2.2.2.1 x.2.2.2.2) * T3.mk (dF K X ![fl x.1] x.2.2.2.2 x.2.2.2.1)) *
      (T3.mk (gG J x.1 x.2.1) * (xc K X J (a 0) (x.2.2.1 0) * (xc K X J (a 1) (x.2.2.1 1) *
        (vJS K W0 W1 H X).S (x.2.2.1 0) (x.2.2.1 1) (fl x.2.1))))
    unfold xc; simp only [← mk_xi]; ring
  exact e1.trans (tdM D.j.loc (D.on _).vd (D.on _).vd D.lp.G_ll D.nl D.n0 s1)

/-- **The second derivative of the one-loop energy.** -/
theorem sum_two : sT (twoW K W1 H X J a) - sT (twoGhost K X J a) + sT (twoGhostSq K X J a) + (1 / 2 : ℝ) • sT (twoQuartic K W0 X J a) -
      (1 / 2 : ℝ) • sT (twoLoop K W0 X J a) -
      (sT (tadW K W0 W1 H X J a) - sT (tadGhost K W0 X J a) + (1 / 2 : ℝ) • sT (tadLoop K W0 X J a)) =
    (1 / 2 : ℝ) • T2 (vJS K W0 W1 H X) fl (inn K.b) (tl J.Go.lab) (Mi K X J) (xc K X J (a 0)) (xc K X J (a 1)) (zX K W0 W1 H X J a) := by
  have h := D.j.loc
  have x0 := (D.on (a 0)).vd
  have x1 := (D.on (a 1)).vd
  have hz : Vd (vJS K W0 W1 H X).wF (zX K W0 W1 H X J a) := (h.ex2 D.lp (D.on (a 0)) (D.on (a 1))).vd
  have lM : LL (fun ψ : {ψ : GLab N // inn K.b ψ} => (vJS K W0 W1 H X).wG ψ.1) (fun a => (vJS K W0 W1 H X).wF (fl a)) (Mi K X J) := D.lp.M_ll
  have t1 : tr (mm (tl J.Go.lab) (rF fl fun i k => Vx (vJS K W0 W1 H X) (xc K X J (a 1)) (xc K X J (a 0)) i k + Sx (vJS K W0 W1 H X) (zX K W0 W1 H X J a) i k)) =
      tr (mm (tl J.Go.lab) (rF fl (Vx (vJS K W0 W1 H X) (xc K X J (a 0)) (xc K X J (a 1))))) +
        tr (mm (tl J.Go.lab) (rF fl (Sx (vJS K W0 W1 H X) (zX K W0 W1 H X J a)))) := by
    have dV := h.dF (h.V_dd x0 x1)
    have dS := h.dF (h.S_dd hz)
    have gG := D.lp.G_ll.gg h.wFf h.wFf
    rw [h.Vx_swap, ← tr_add (sm_diag_mm h.wFf h.wFf gG dV) (sm_diag_mm h.wFf h.wFf gG dS),
      ← mm_add_right (sm_ll h.wFf h.wFf h.wFf D.lp.G_ll (dV.ll h.wFf h.wFf)) (sm_ll h.wFf h.wFf h.wFf D.lp.G_ll (dS.ll h.wFf h.wFf))]
    rfl
  have t2 : tr (mm (Mi K X J) (rH fl (inn K.b) fun k φ => E2x (vJS K W0 W1 H X) (xc K X J (a 1)) (xc K X J (a 0)) k φ +
      Ex (vJS K W0 W1 H X) (zX K W0 W1 H X J a) k φ)) =
      tr (mm (Mi K X J) (rH fl (inn K.b) (E2x (vJS K W0 W1 H X) (xc K X J (a 0)) (xc K X J (a 1))))) +
        tr (mm (Mi K X J) (rH fl (inn K.b) (Ex (vJS K W0 W1 H X) (zX K W0 W1 H X J a)))) := by
    have dV := h.dH (h.E2_dd x0 x1)
    have dS := h.dH (h.E_dd hz)
    have gM := lM.gg h.wGi h.wFf
    rw [h.E2x_swap, ← tr_add (sm_diag_mm h.wGi h.wFf gM dV) (sm_diag_mm h.wGi h.wFf gM dS),
      ← mm_add_right (sm_ll h.wGi h.wFf h.wGi lM (dV.ll h.wFf h.wGi)) (sm_ll h.wGi h.wFf h.wGi lM (dS.ll h.wFf h.wGi))]
    rfl
  have lP : LP (vJS K W0 W1 H X) fl (inn K.b) (tl J.Go.lab) (Mi K X J) := D.lp
  rw [h.T2_symm lP x0 x1 hz]
  unfold T2 E2
  rw [t1, t2, sum_twoW D, sum_twoGhost D, sum_twoGhostSq D, sum_twoQuartic D, sum_twoLoop D, sum_tadW D, sum_tadGhost D, sum_tadLoop D]
  module

end YMFlow.M3.Proofs.Retained
