module

public import YMFlow.M2.Proofs.FixedField.S1.Gc
public import YMFlow.M2.Proofs.FixedField.S1.Step1
public import YMFlow.M2.Proofs.FixedField.S1.Dir

/-!
# l.fixedfield: the shifted action `Fa(A, a) = Φ(e^{ιa}U_*(e^A), e^A) - Φ(U_*(e^A), e^A)` is smooth at `0`

`F0 B (σ, a) = Fa(σB, a)` by definition; `Fa` agrees near `0` with the flat model
`Fphi(Bch(ιa, L(A)), A) - Fphi(Bch(0, L(A)), A)`.
-/

@[expose] public section

noncomputable section

open scoped Topology
open Filter Metric

open YMFlow.Lib.Taylor (Fphi)

namespace YMFlow.M2.Proofs.FixedField.S1

variable {N : ℕ} {ε c : ℝ} {Cj : ℕ → ℝ}

variable (K : Construction N ε) {q : ℕ} (W : Fin (q + 1) → LocalAction N c Cj) {Lc : ℕ+}
  (Ustar : Field (Torus Lc) (SU N) → Field (Torus (K.fineSide Lc)) (SU N))

/-- The shifted action as a function of the coarse field and the free coordinates. -/
def Fa (p : Field (Torus Lc) (Lie N) × FE K Lc) : ℝ :=
  torusPhi K (W 0) (Uz K Lc (Ustar (expField p.1)) p.2) (expField p.1) -
    torusPhi K (W 0) (Ustar (expField p.1)) (expField p.1)

/-- The flat model of `Fa`. -/
def GA (p : Field (Torus Lc) (Lie N) × FE K Lc) : ℝ :=
  Fphi K (W 0) Lc (Bch (iotaF K Lc p.2, Lf K Ustar p.1), p.1) -
    Fphi K (W 0) Lc (Bch (0, Lf K Ustar p.1), p.1)

variable {K W Ustar} {H : HaarChart N} {δ C r r' cH : ℝ}

theorem Fa_eq_GA (hR : Rad K W Lc H δ C) (hT : CritT K (W 0) Lc r r' cH Ustar) (hrδ : 3 * C * r ≤ δ)
    {A : Field (Torus Lc) (Lie N)} (hA : ∀ f, absSU (Vs A 1 f) ≤ r') {a : FE K Lc}
    (ha : ‖iotaF K Lc a‖ ≤ 3 * r) : Fa K W Ustar (A, a) = GA K W Ustar (A, a) := by
  have h := F0_eq hR hT hrδ hA ha
  rw [Lfull_one, one_smul] at h
  rw [GA, ← h]
  simp [F0, Fa, U0, Vs]

theorem Fa_eventuallyEq (hN : 0 < N) (hR : Rad K W Lc H δ C) (hT : CritT K (W 0) Lc r r' cH Ustar)
    (hrδ : 3 * C * r ≤ δ) (hr : 0 < r) (hr' : 0 < r') :
    Fa K W Ustar =ᶠ[𝓝 (0 : Field (Torus Lc) (Lie N) × FE K Lc)] GA K W Ustar := by
  have h1 : ∀ᶠ p in 𝓝 (0 : Field (Torus Lc) (Lie N) × FE K Lc), ∀ f, absSU (Vs p.1 1 f) ≤ r' :=
    (continuous_fst.tendsto (0 : Field (Torus Lc) (Lie N) × FE K Lc)).eventually
      (eventually_small (Lc := Lc) hN hr')
  have h2 : ∀ᶠ p in 𝓝 (0 : Field (Torus Lc) (Lie N) × FE K Lc), ‖iotaF K Lc p.2‖ ≤ 3 * r := by
    have hc : Continuous (fun p : Field (Torus Lc) (Lie N) × FE K Lc => ‖iotaF K Lc p.2‖) :=
      continuous_norm.comp ((iotaF K Lc).continuous.comp continuous_snd)
    have := hc.tendsto (0 : Field (Torus Lc) (Lie N) × FE K Lc)
    simp only [Prod.snd_zero, map_zero, norm_zero] at this
    exact this.eventually (ge_mem_nhds (by positivity))
  exact (h1.and h2).mono fun p hp => Fa_eq_GA hR hT hrδ hp.1 hp.2

theorem contDiffAt_GA (hN : 0 < N) (hR : Rad K W Lc H δ C) (hT : CritT K (W 0) Lc r r' cH Ustar)
    (hrδ : 3 * C * r ≤ δ) (hr' : 0 < r') :
    ContDiffAt ℝ 6 (GA K W Ustar) (0 : Field (Torus Lc) (Lie N) × FE K Lc) := by
  obtain ⟨n1, n2⟩ := norm_pair0 (B := (0 : Field (Torus Lc) (Lie N))) hN hR hT hrδ hr'
  rw [Lfull_zero'] at n1 n2
  have hL : ContDiffAt ℝ 6 (fun p : Field (Torus Lc) (Lie N) × FE K Lc => Lf K Ustar p.1) 0 :=
    (contDiffAt_Lf K Ustar hT.smooth 6).comp (0 : Field (Torus Lc) (Lie N) × FE K Lc) contDiffAt_fst
  have hι : ContDiffAt ℝ 6 (fun p : Field (Torus Lc) (Lie N) × FE K Lc => iotaF K Lc p.2) 0 :=
    ((iotaF K Lc).contDiff.comp contDiff_snd).contDiffAt
  have hb := hR.bch_smooth _ n1
  have hb1 := cdComp hb (hι.prodMk hL) (by simp)
  have hb2 := cdComp hb ((contDiffAt_const (c := (0 : Fld K Lc))).prodMk hL) (by simp)
  have hF := hR.phi_smooth (Bch ((0 : Fld K Lc), Lf K Ustar 0), (0 : Field (Torus Lc) (Lie N)))
    (by rw [Prod.norm_def]; simpa using n2)
  exact (cdComp hF (hb1.prodMk contDiffAt_fst) (by simp)).sub (cdComp hF (hb2.prodMk contDiffAt_fst) (by simp))

theorem contDiffAt_Fa (hN : 0 < N) (hR : Rad K W Lc H δ C) (hT : CritT K (W 0) Lc r r' cH Ustar)
    (hrδ : 3 * C * r ≤ δ) (hr : 0 < r) (hr' : 0 < r') :
    ContDiffAt ℝ 6 (Fa K W Ustar) (0 : Field (Torus Lc) (Lie N) × FE K Lc) :=
  (contDiffAt_GA hN hR hT hrδ hr').congr_of_eventuallyEq (Fa_eventuallyEq hN hR hT hrδ hr hr')

/-- The second derivative in the second variable through the iterated derivative of a slice. -/
theorem fderiv2_inr {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : E × F → ℝ} {x : E} (hf : ContDiffAt ℝ 2 f (x, 0)) (u v : F) :
    fderiv ℝ (fderiv ℝ f) (x, 0) (0, u) (0, v) = iteratedFDeriv ℝ 2 (fun a => f (x, a)) 0 ![u, v] := by
  have h2 := iteratedFDeriv_two_apply (𝕜 := ℝ) f (x, 0) ![(0, u), (0, v)]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h2
  rw [← h2]
  have h := iter_affine (j := 2) hf (ContinuousLinearMap.inr ℝ E F)
  have e : (fun t => f ((x, 0) + ContinuousLinearMap.inr ℝ E F t)) = fun a => f (x, a) := by
    funext t; simp
  rw [e] at h
  rw [h, ContinuousMultilinearMap.compContinuousLinearMap_apply]
  congr 1
  funext k
  fin_cases k <;> simp

end YMFlow.M2.Proofs.FixedField.S1
