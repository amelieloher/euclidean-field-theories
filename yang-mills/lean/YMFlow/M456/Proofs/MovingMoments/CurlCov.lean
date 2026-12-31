module

public import YMFlow.M456.Proofs.MovingMoments.Gauss
public import YMFlow.Lib.Torus.PA1
public import YMFlow.Lib.Torus.Torus02
public import YMFlow.Lib.Misc.Misc10

/-!
# l.movingmoments: the Gaussian variance of a plaquette (13:257, 13:259)

`⟨f_{p,u_a}, C f_{p,u_a}⟩ = curlCov(C, p, p)`; the kernels `covKernel Y` are translation invariant, so
`curlCov(C, p, p)` depends only on the orientation of `p`; the covariance matrix of the coordinates on a finite
set of links is positive semidefinite if those of all finite families are.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M456.Proofs.MovingMoments

open YMFlow YMFlow.M456

variable {N : ℕ}

/-- `⟨f_{p,u_a}, C f_{p,u_a}⟩ = Σ_{s,s'} ±C(p_s, p_{s'})` (13:259). -/
theorem lieInner_testField_act (q : Plaq ℤ) (a : LieIdx N) (Cv : Kern) :
    lieInner (testField q (lieBasis N a)) (Cv.act (testField q (lieBasis N a))) = curlCov Cv q q := by
  set S := Finset.univ.image q.links
  have hz : ∀ e ∉ S, curlTest q e = 0 := fun e he => YMFlow.Lib.Torus.curlTest_support q e he
  have hh : ∀ e ∉ S, testField q (lieBasis N a) e = 0 := fun e he => by
    simp only [testField, hz e he, zero_smul]
  rw [lieInner_act_eq hh hh Cv]
  have hu : inner ℝ (lieBasis N a) (lieBasis N a) = (1 : ℝ) := by
    rw [real_inner_self_eq_norm_sq, (lieBasis N).orthonormal.1 a, one_pow]
  have e1 : ∀ e f, Cv e f * inner ℝ (testField q (lieBasis N a) e) (testField q (lieBasis N a) f) =
      curlTest q e * (curlTest q f * Cv e f) := fun e f => by
    simp only [testField, real_inner_smul_left, real_inner_smul_right, hu]
    ring
  simp_rw [e1]
  have e2 : ∀ e, ∑ f ∈ S, curlTest q e * (curlTest q f * Cv e f) =
      curlTest q e * ∑ s : Fin 4, plaqSign s * Cv e (q.links s) := fun e => by
    rw [← Finset.mul_sum, ← YMFlow.Lib.Torus.tsum_curlTest_mul q (fun f => Cv e f)]
    congr 1
    exact (tsum_eq_sum (s := S) fun f hf => by rw [hz f hf, zero_mul]).symm
  simp_rw [e2]
  have e3 : ∑' e, curlTest q e * ∑ s : Fin 4, plaqSign s * Cv e (q.links s) =
      ∑ e ∈ S, curlTest q e * ∑ s : Fin 4, plaqSign s * Cv e (q.links s) :=
    tsum_eq_sum fun e he => by simp only [hz e he, zero_mul]
  rw [← e3, YMFlow.Lib.Torus.tsum_curlTest_mul q (fun e => ∑ s : Fin 4, plaqSign s * Cv e (q.links s))]
  unfold curlCov
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s' _ => ?_
  ring

/-- `covKernel Y` is translation invariant. -/
theorem covKernel_shift (Y : (Dir → ℝ) → Matrix Dir Dir ℂ) (v : Pt ℤ) (e e' : Link ℤ) :
    covKernel Y (e.1 + v, e.2) (e'.1 + v, e'.2) = covKernel Y e e' := by
  have hfun : ∀ k : Dir → ℝ, ewave k (e.1 + v) * star (ewave k (e'.1 + v)) * Y k e.2 e'.2 =
      ewave k e.1 * star (ewave k e'.1) * Y k e.2 e'.2 := fun k => by
    rw [YMFlow.Lib.Misc.ewave_add', YMFlow.Lib.Misc.ewave_add', star_mul]
    have h := YMFlow.Lib.Torus.ewave_mul_star k v
    calc ewave k e.1 * ewave k v * (star (ewave k v) * star (ewave k e'.1)) * Y k e.2 e'.2
        = ewave k e.1 * star (ewave k e'.1) * Y k e.2 e'.2 * (ewave k v * star (ewave k v)) := by ring
      _ = _ := by rw [h, mul_one]
  unfold covKernel
  simp only [hfun]

/-- The links of the plaquette `(x, ij)` are those of `(0, ij)` shifted by `x`. -/
theorem links_shift (x : Pt ℤ) (ij : {ij : Dir × Dir // ij.1 < ij.2}) (s : Fin 4) :
    Plaq.links ((x, ij) : Plaq ℤ) s = ((Plaq.links (((0 : Pt ℤ), ij) : Plaq ℤ) s).1 + x,
      (Plaq.links (((0 : Pt ℤ), ij) : Plaq ℤ) s).2) := by
  fin_cases s <;> simp [Plaq.links] <;> abel

/-- `curlCov(covKernel Y, p, p)` depends only on the orientation of `p`. -/
theorem curlCov_shift (Y : (Dir → ℝ) → Matrix Dir Dir ℂ) (q : Plaq ℤ) :
    curlCov (covKernel Y) q q = curlCov (covKernel Y) ((0 : Pt ℤ), q.2) ((0 : Pt ℤ), q.2) := by
  unfold curlCov
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun s' _ => ?_
  rw [show q = (q.1, q.2) from rfl, links_shift q.1 q.2 s, links_shift q.1 q.2 s', covKernel_shift]

/-- The covariance matrix of the coordinates on the links of `X` is positive semidefinite. -/
theorem covX_psd {Γ : Kern} (hG : ∀ (l : ℕ) (es : Fin l → Link ℤ), (covMat (N := N) Γ es).PosSemidef)
    (X : Finset (Link ℤ)) :
    (show Matrix (X × LieIdx N) (X × LieIdx N) ℝ from
      fun q q' => if q.2 = q'.2 then Γ q.1 q'.1 else 0).PosSemidef := by
  have h := (hG X.card fun i => (X.equivFin.symm i : Link ℤ)).submatrix
    (fun q : X × LieIdx N => (X.equivFin q.1, q.2))
  convert h using 1
  funext q q'
  simp [covMat, Matrix.submatrix]

end YMFlow.M456.Proofs.MovingMoments
