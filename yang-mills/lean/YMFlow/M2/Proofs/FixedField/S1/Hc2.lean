module

public import YMFlow.M2.Proofs.FixedField.S1.Hc
public import YMFlow.M2.Proofs.FixedField.S1.Data

/-!
# l.fixedfield: `𝓗(A) = W_1(U_*(e^A)) + ½ log det M(A)` is C³ at `0`, and `hfun B σ = 𝓗(σB)` near `σ = 0`

`M(A)` is the symmetrised Hessian of `a ↦ Fa(A, a)` at `a = 0`.
-/

@[expose] public section

noncomputable section

open scoped Topology
open Filter Metric Matrix

namespace YMFlow.M2.Proofs.FixedField.S1

variable {N : ℕ} {ε c : ℝ} {Cj : ℕ → ℝ}

variable (K : Construction N ε) {q : ℕ} (W : Fin (q + 1) → LocalAction N c Cj) {Lc : ℕ+}
  (Ustar : Field (Torus Lc) (SU N) → Field (Torus (K.fineSide Lc)) (SU N))

/-- The symmetrised Hessian of `a ↦ Fa(A, a)` at `0`. -/
def Mm (A : Field (Torus Lc) (Lie N)) : Matrix (FreeT K.b (K.fineSide Lc) × LieIdx N)
    (FreeT K.b (K.fineSide Lc) × LieIdx N) ℝ := fun i j =>
  (iteratedFDeriv ℝ 2 (fun a => Fa K W Ustar (A, a)) 0 ![EuclideanSpace.single i 1, EuclideanSpace.single j 1] +
    iteratedFDeriv ℝ 2 (fun a => Fa K W Ustar (A, a)) 0 ![EuclideanSpace.single j 1, EuclideanSpace.single i 1]) / 2

/-- `𝓗(A) = W_1(U_*(e^A)) + ½ log det M(A)`. -/
def Hc (A : Field (Torus Lc) (Lie N)) : ℝ :=
  ∑ h ∈ Finset.univ.filter (fun h : Fin (q + 1) => (h : ℕ) = 1), Wc K W Ustar h A +
    1 / 2 * Real.log (Mm K W Ustar A).det

/-- The plane of the directions `e_i`, `e_j`. -/
def Lij (i j : FreeT K.b (K.fineSide Lc) × LieIdx N) : ℝ × ℝ →L[ℝ] FE K Lc :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (EuclideanSpace.single i 1) +
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (EuclideanSpace.single j 1)

/-- `Fa(A, ·)` on the plane of `e_i`, `e_j`. -/
def phiij (A : Field (Torus Lc) (Lie N)) (i j : FreeT K.b (K.fineSide Lc) × LieIdx N) (p : ℝ × ℝ) : ℝ :=
  Fa K W Ustar (A, Lij K i j p)

variable {K W Ustar} {H : HaarChart N} {δ C r r' cH : ℝ}

theorem hmat_eq_Mm {B : Field (Torus Lc) (Lie N)} {σ : ℝ} (hc : ContDiffAt ℝ 2 (F0 K W Ustar B) (σ, 0)) :
    hmat (F0 K W Ustar B) σ = Mm K W Ustar (σ • B) := by
  ext i j
  simp only [hmat, Mm, evec]
  rw [fderiv2_inr hc, fderiv2_inr hc]
  rfl

theorem iter_eq_phiij {A : Field (Torus Lc) (Lie N)} (hc : ContDiffAt ℝ 2 (fun a => Fa K W Ustar (A, a)) 0)
    (i j : FreeT K.b (K.fineSide Lc) × LieIdx N) :
    iteratedFDeriv ℝ 2 (fun a => Fa K W Ustar (A, a)) 0 ![EuclideanSpace.single i 1, EuclideanSpace.single j 1] =
      fderiv ℝ (fderiv ℝ (phiij K W Ustar A i j)) 0 (1, 0) (0, 1) := by
  have h2 := iteratedFDeriv_two_apply (𝕜 := ℝ) (phiij K W Ustar A i j) 0 ![(1, 0), (0, 1)]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h2
  rw [← h2]
  have h := iter_affine (j := 2) hc (Lij K i j)
  simp only [zero_add] at h
  rw [show phiij K W Ustar A i j = fun t => Fa K W Ustar (A, Lij K i j t) from rfl, h,
    ContinuousMultilinearMap.compContinuousLinearMap_apply]
  congr 1
  funext k
  fin_cases k <;> simp [Lij]

theorem contDiffAt_phiij2 (hN : 0 < N) (hR : Rad K W Lc H δ C) (hT : CritT K (W 0) Lc r r' cH Ustar)
    (hrδ : 3 * C * r ≤ δ) (hr : 0 < r) (hr' : 0 < r') (i j : FreeT K.b (K.fineSide Lc) × LieIdx N) :
    ContDiffAt ℝ 4 (fun A => fderiv ℝ (fderiv ℝ (phiij K W Ustar A i j)) 0) 0 := by
  have hF := contDiffAt_Fa hN hR hT hrδ hr hr'
  have h1 : ContDiffAt ℝ 6 (Function.uncurry fun (x : Field (Torus Lc) (Lie N) × (ℝ × ℝ)) (p : ℝ × ℝ) =>
      Fa K W Ustar (x.1, Lij K i j p)) ((0 : Field (Torus Lc) (Lie N) × (ℝ × ℝ)), (0 : ℝ × ℝ)) := by
    have h1' : ContDiffAt ℝ 6 (fun z : (Field (Torus Lc) (Lie N) × (ℝ × ℝ)) × (ℝ × ℝ) =>
        Fa K W Ustar (z.1.1, Lij K i j z.2)) 0 :=
      cdComp (g := Fa K W Ustar) hF ((contDiffAt_fst.comp _ contDiffAt_fst).prodMk
        ((Lij K i j).contDiff.contDiffAt.comp _ contDiffAt_snd)) (by simp)
    exact h1'
  have hG1 := ContDiffAt.fderiv (m := 5) (g := Prod.snd) h1 contDiffAt_snd (by norm_num)
  have hG2 := ContDiffAt.fderiv (m := 4) (n := 5)
    (f := fun (A : Field (Torus Lc) (Lie N)) (p : ℝ × ℝ) =>
      fderiv ℝ (fun p' => Fa K W Ustar (A, Lij K i j p')) p) (g := fun _ => (0 : ℝ × ℝ))
    (hG1 : ContDiffAt ℝ 5 _ ((0 : Field (Torus Lc) (Lie N)), (0 : ℝ × ℝ))) contDiffAt_const (by norm_num)
  exact hG2

theorem contDiffAt_Mm_det (hN : 0 < N) (hR : Rad K W Lc H δ C) (hT : CritT K (W 0) Lc r r' cH Ustar)
    (hrδ : 3 * C * r ≤ δ) (hr : 0 < r) (hr' : 0 < r') :
    ContDiffAt ℝ 3 (fun A => (Mm K W Ustar A).det) 0 := by
  have hF := contDiffAt_Fa hN hR hT hrδ hr hr'
  have hp : Continuous (fun A : Field (Torus Lc) (Lie N) => ((A, 0) : Field (Torus Lc) (Lie N) × FE K Lc)) :=
    continuous_id.prodMk continuous_const
  set Me : Field (Torus Lc) (Lie N) → Matrix (FreeT K.b (K.fineSide Lc) × LieIdx N)
      (FreeT K.b (K.fineSide Lc) × LieIdx N) ℝ := fun A i j =>
    (fderiv ℝ (fderiv ℝ (phiij K W Ustar A i j)) 0 (1, 0) (0, 1) +
      fderiv ℝ (fderiv ℝ (phiij K W Ustar A j i)) 0 (1, 0) (0, 1)) / 2
  have hev : ∀ᶠ A in 𝓝 (0 : Field (Torus Lc) (Lie N)), Mm K W Ustar A = Me A := by
    have := (hp.tendsto 0).eventually (hF.eventually (by simp))
    refine this.mono fun A hA => ?_
    have hc : ContDiffAt ℝ 2 (fun a => Fa K W Ustar (A, a)) 0 :=
      cdComp (hA.of_le (by norm_num)) (contDiffAt_const.prodMk contDiffAt_id) rfl
    ext i j
    simp only [Mm, Me, iter_eq_phiij hc]
  have he : ∀ i j, ContDiffAt ℝ 3 (fun A => Me A i j) 0 := fun i j => by
    refine ContDiffAt.div_const (ContDiffAt.add ?_ ?_) _ <;>
      exact ((((contDiffAt_phiij2 hN hR hT hrδ hr hr' _ _).clm_apply contDiffAt_const).clm_apply
        contDiffAt_const).of_le (by norm_num))
  have hdet : ContDiffAt ℝ 3 (fun A => (Me A).det) 0 := by
    simp only [det_apply']
    exact ContDiffAt.sum fun p _ => contDiffAt_const.mul (contDiffAt_prod fun i _ => he _ _)
  exact hdet.congr_of_eventuallyEq (hev.mono fun A hA => by
    show (Mm K W Ustar A).det = (Me A).det
    rw [hA])

theorem contDiffAt_Hc (hN : 0 < N) (hR : Rad K W Lc H δ C) (hT : CritT K (W 0) Lc r r' cH Ustar)
    (hrδ : 3 * C * r ≤ δ) (hr : 0 < r) (hr' : 0 < r') (hdet : 0 < (Mm K W Ustar 0).det) :
    ContDiffAt ℝ 3 (Hc K W Ustar) 0 :=
  (ContDiffAt.sum fun h _ => ((contDiffAt_Wc hN hR hT hrδ hr' h).of_le (by norm_num))).add
    (contDiffAt_const.mul ((contDiffAt_Mm_det hN hR hT hrδ hr hr').log hdet.ne'))

theorem hfun_eventually (hN : 0 < N) (hR : Rad K W Lc H δ C) (hT : CritT K (W 0) Lc r r' cH Ustar)
    (hrδ : 3 * C * r ≤ δ) (hr : 0 < r) (hr' : 0 < r') (B : Field (Torus Lc) (Lie N)) :
    hfun K W Ustar B =ᶠ[𝓝 0] fun σ => Hc K W Ustar (σ • B) := by
  obtain ⟨σ₀, hσ₀, hS⟩ := exists_sigma0 hN hR hT hr hr' hrδ B
  have hev : ∀ᶠ σ in 𝓝 (0 : ℝ), |σ| ≤ σ₀ := by
    have := (continuous_abs.tendsto (0 : ℝ)).eventually (ge_mem_nhds (by simpa using hσ₀))
    simpa using this
  refine hev.mono fun σ hσ => ?_
  obtain ⟨-, hE, hG⟩ := hS σ hσ
  have hc : ContDiffAt ℝ 2 (F0 K W Ustar B) (σ, 0) := (hG.of_le (by norm_num)).congr_of_eventuallyEq hE
  simp only [hfun, Hc, hmat_eq_Mm hc, wfun_eq_Wc]

theorem Mm_zero_det_pos (hN : 0 < N) (hR : Rad K W Lc H δ C) (hT : CritT K (W 0) Lc r r' cH Ustar)
    (hcH : 0 < cH) (hr : 0 < r) (hr' : 0 < r') (hrδ2 : 3 * C ^ 2 * r ≤ δ) :
    0 < (Mm K W Ustar 0).det := by
  obtain ⟨σ₀, hσ₀, -, hE⟩ := expData (Ustar := Ustar) hN hR hT hcH hr hr' hrδ2 0
  have h := (hmat_posDef hE.c_pos (hE.coer0 0 (by simpa using hσ₀.le))).det_pos
  have hrδ : 3 * C * r ≤ δ := by
    have := hR.one_le_C
    have : C * r ≤ C ^ 2 * r := mul_le_mul_of_nonneg_right (by nlinarith) hr.le
    linarith
  obtain ⟨σ₁, hσ₁, hS⟩ := exists_sigma0 hN hR hT hr hr' hrδ 0
  obtain ⟨-, hE0, hG⟩ := hS 0 (by simpa using hσ₁.le)
  have hc : ContDiffAt ℝ 2 (F0 K W Ustar 0) (0, 0) := (hG.of_le (by norm_num)).congr_of_eventuallyEq hE0
  rwa [hmat_eq_Mm hc, smul_zero] at h

end YMFlow.M2.Proofs.FixedField.S1
