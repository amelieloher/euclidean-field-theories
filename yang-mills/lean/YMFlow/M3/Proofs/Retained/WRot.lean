module

public import YMFlow.M3.Proofs.Retained.ActF
public import YMFlow.M3.Proofs.Retained.RotP
public import YMFlow.M3.Proofs.Retained.PairJ
public import YMFlow.M3.Proofs.Retained.MixV
public import YMFlow.M3.Proofs.Retained.KerV
public import YMFlow.Lib.Ward.RAA1
public import YMFlow.Lib.Critical.RAC1

/-!
# x.retained, stage W1: the second derivatives of `𝒲` in the two coordinates

`act_fine`, `act_frot`: the vertices of `W₁` at `exp(A)Ũ^{(t)}` are the vertices in the transport coordinates with rotated slots. `haar_frot`: the
second derivatives of `-log 𝔥` with rotated slots are those of `-log(J/J(0))`. `w2_fine`: the two together. `w2_mix`, `w2_coarse`: the
second derivatives with coarse slots.
-/

@[expose] public section

noncomputable section

open Set Metric Filter Topology
open YMFlow.Lib.Taylor hiding D3
open YMFlow.Lib.Ward hiding Lg_near
open YMFlow.Lib.Critical hiding rJ hJ
open YMFlow.Lib.SUChart (matActLin)
open YMFlow.M3.Retained (fl)
open scoped Classical

namespace YMFlow.M3.Proofs.Retained

open VX

variable {N : ℕ} {ε : ℝ} (K : Construction N ε) (X : Lie N) {c : ℝ} {Cj : ℕ → ℝ}

section Act

variable (W : LocalTerms N c Cj)

/-- The vertices at `Ũ^{(t)}` in the transport coordinates. -/
theorem act_fine {d : ℕ} [NeZero d] (t : ℝ) (es : Fin d → Link ℤ) (Ys : Fin d → Lie N) : actionDerivZ W (magTilde K.b X t) es Ys =
    transDerivW W (fineX K.b X) t es fun r => matAct (rJ K X t (.inl (es r))) (Ys r) := by
  unfold actionDerivZ transDerivW
  refine tsum_congr fun p => ?_
  unfold dirDeriv
  refine congrArg (fun F : (Fin d → ℝ) → ℝ => iteratedFDeriv ℝ d F 0 fun r => Pi.single r 1) (funext fun s => ?_)
  have e1 := fine_rot K X t (Sum.elim (0 + ∑ r, s r • atLink (es r) (Ys r)) 0)
  have e2 : jFine (Sum.elim (0 + ∑ r, s r • atLink (es r) (Ys r)) (0 : Field ℤ (Lie N))) = 0 + ∑ r, s r • atLink (es r) (Ys r) := rfl
  have e3 : jFine (rot K X t (Sum.elim (0 + ∑ r, s r • atLink (es r) (Ys r)) 0)) =
      0 + ∑ r, s r • atLink (es r) (matAct (rJ K X t (.inl (es r))) (Ys r)) := funext fun e => by
    show matActLin (rJ K X t (.inl e)) ((0 + ∑ r, s r • atLink (es r) (Ys r)) e) = _
    rw [zero_add, zero_add, Finset.sum_apply, Finset.sum_apply, map_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Pi.smul_apply, Pi.smul_apply, map_smul]
    congr 1
    unfold atLink
    by_cases h : e = es r
    · subst h
      rw [Pi.single_eq_same, Pi.single_eq_same]; rfl
    · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne h, map_zero]
  rw [e2, e3] at e1
  beta_reduce
  rw [e1]
  have h : ∀ (g : Gauge ℤ N) (U : Field ℤ (SU N)), translate p.1 (gaugeAct g U) = gaugeAct (fun z => g (z + p.1)) (translate p.1 U) := fun g U => by
    funext f
    simp [translate, gaugeAct, Link.tgt, add_right_comm]
  rw [h, W.gauge]

/-- **The vertices at `Ũ^{(t)}` are rotated vertices.** -/
theorem act_frot {d : ℕ} (is : Fin (d + 1) → FLab N) :
    (tT fun t => actionDerivZ W (magTilde K.b X t) (lk is) (bs is)) =
      ∑ β : Fin (d + 1) → LieIdx N, (∏ r, rT K X (.inl (is r).1) (β r) (is r).2) * T3.mk (phiVert W (fineX K.b X) fun r => ((is r).1, β r)) := by
  have e : (fun t => actionDerivZ W (magTilde K.b X t) (lk is) (bs is)) = fun t => ∑ β : Fin (d + 1) → LieIdx N,
      (∏ r, rJ K X t (.inl (is r).1) (β r) (is r).2) * transDerivW W (fineX K.b X) t (fun r => (is r).1) fun r => lieBasis N (β r) := funext fun t => by
    rw [act_fine]
    exact YMFlow.Lib.Taylor.transDerivW_matAct W (fineX K.b X) t (lk is) (fun r => rJ K X t (.inl (is r).1)) fun r => (is r).2
  have hp : ∀ β : Fin (d + 1) → LieIdx N, ContDiff ℝ 2 fun t => ∏ r, rJ K X t (.inl (is r).1) (β r) (is r).2 := fun β =>
    contDiff_prod fun r _ => rJ_smooth K X _ _ _
  have hv : ∀ β : Fin (d + 1) → LieIdx N, ContDiff ℝ 2 fun t => transDerivW W (fineX K.b X) t (fun r => (is r).1) fun r => lieBasis N (β r) := fun β => by
    exact_mod_cast contDiff_transDerivW W (fineX K.b X) (fun r => (is r).1) (fun r => lieBasis N (β r)) 2
  rw [e, tT_sum _ _ fun β => (hp β).contDiffAt.mul (hv β).contDiffAt]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [tT_mul (hp β).contDiffAt (hv β).contDiffAt, tT_prod _ fun r => rJ_smooth K X _ _ _]
  rfl

end Act

section Haar

variable (H : HaarChart N)

/-- The Haar density in the rotated coordinates. -/
theorem hL_rJ (t : ℝ) (e : Link ℤ) : (fun Y => hL H (fineX K.b X) e t (matActLin (rJ K X t (.inl e)) Y)) =ᶠ[𝓝 0] logUpsilonNeg H := by
  filter_upwards [ball_mem_nhds (0 : Lie N) H.r_pos] with Y hY
  show logUpsilonNeg H (matAct (Upsilon (fineX K.b X) t (ptR e.1) (midpt e)) (matAct (rJ K X t (.inl e)) Y)) = _
  have h : matAct (Upsilon (fineX K.b X) t (ptR e.1) (midpt e)) (matAct (rJ K X t (.inl e)) Y) = adSU (gTree K X t e.1)⁻¹ Y :=
    trA_rot K X t (Sum.elim (fun _ => Y) 0) e
  rw [h, logUps_ad H _ hY]

/-- The second derivatives of the Haar density with rotated slots. -/
theorem haar_pt (t : ℝ) (a b : FLab N) : ∑ α, rJ K X t (.inl a.1) α a.2 * ∑ β, vH2 (hL H (fineX K.b X)) (a.1, α) (b.1, β) t * rJ K X t (.inl b.1) β b.2 =
    dirDeriv (negLogHaarZ H) 0 (lk ![a, b]) (bs ![a, b]) := by
  rw [negLogHaarZ_val H _ _ 0]
  by_cases h : a.1 = b.1
  swap
  · rw [if_neg fun q => h (q 1).symm]
    refine Finset.sum_eq_zero fun α _ => ?_
    rw [Finset.sum_eq_zero fun β _ => ?_, mul_zero]
    unfold vH2; rw [if_neg h, zero_mul]
  rw [if_pos fun r => by fin_cases r; exacts [rfl, h.symm]]
  have hs : ContDiffAt ℝ 2 (hL H (fineX K.b X) a.1 t) 0 := (gaugeV_one H (fineX K.b X)).hsm a.1 t 2
  have e1 := it_lin (matActLin (rJ K X t (.inl a.1))) (d := 2) (t := hL H (fineX K.b X) a.1 t) hs ![lieBasis N a.2, lieBasis N b.2]
  have e2 := (hL_rJ K X H t a.1).iteratedFDeriv ℝ 2
  have e3 : iteratedFDeriv ℝ 2 (logUpsilonNeg H) 0 (bs ![a, b]) = iteratedFDeriv ℝ 2 (logUpsilonNeg H) 0 ![lieBasis N a.2, lieBasis N b.2] :=
    congrArg _ (by funext r; fin_cases r <;> rfl)
  rw [e3, ← e2.self_of_nhds, e1, iteratedFDeriv_two_apply]
  show _ = fderiv ℝ (fderiv ℝ (hL H (fineX K.b X) a.1 t)) 0 (matActLin (rJ K X t (.inl a.1)) (lieBasis N a.2))
    (matActLin (rJ K X t (.inl a.1)) (lieBasis N b.2))
  rw [matActL_basis, matActL_basis]
  simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
  unfold vH2; rw [if_pos h, ← h]; ring

end Haar

end YMFlow.M3.Proofs.Retained
