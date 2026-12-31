module

public import YMFlow.M2.Proofs.FixedField.S1.Gfun
public import YMFlow.M2.Proofs.FixedField.S1.LSmoothA

/-!
# l.fixedfield: `𝒢(A) = Φ(U_*(e^A), e^A)` and `W_h(U_*(e^A))` are smooth at `A = 0`

`gfun B σ = 𝒢(σB)` and `wfun B h σ = 𝒲_h(σB)` by definition.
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

/-- `𝒢(A) = Φ(U_*(e^A), e^A)`. -/
def Gc (A : Field (Torus Lc) (Lie N)) : ℝ := torusPhi K (W 0) (Ustar (expField A)) (expField A)

/-- `𝒲_h(A) = W_h(U_*(e^A))`. -/
def Wc (h : Fin (q + 1)) (A : Field (Torus Lc) (Lie N)) : ℝ := (W h).onTorus (Ustar (expField A))

theorem gfun_eq_Gc (B : Field (Torus Lc) (Lie N)) (σ : ℝ) : gfun K W Ustar B σ = Gc K W Ustar (σ • B) := rfl

theorem wfun_eq_Wc (B : Field (Torus Lc) (Lie N)) (h : Fin (q + 1)) (σ : ℝ) :
    wfun K W Ustar B h σ = Wc K W Ustar h (σ • B) := rfl

theorem Lfull_one (A : Field (Torus Lc) (Lie N)) : Lfull K Ustar A 1 = Lf K Ustar A := by
  funext e; simp [Lfull, Lf, U0, Vs]

theorem Lfull_zero' (B : Field (Torus Lc) (Lie N)) : Lfull K Ustar B 0 = Lf K Ustar 0 := by
  funext e; simp [Lfull, Lf, U0, Vs]

variable {K W Ustar} {H : HaarChart N} {δ C r r' cH : ℝ}

theorem eventually_small (hN : 0 < N) (hr' : 0 < r') :
    ∀ᶠ A in 𝓝 (0 : Field (Torus Lc) (Lie N)), ∀ f, absSU (Vs A 1 f) ≤ r' := by
  have h1 : Tendsto (fun A : Field (Torus Lc) (Lie N) => |(1 : ℝ)| * ‖A‖) (𝓝 0) (𝓝 0) := by
    have hc : Continuous (fun A : Field (Torus Lc) (Lie N) => |(1 : ℝ)| * ‖A‖) :=
      continuous_const.mul continuous_norm
    simpa using hc.tendsto (0 : Field (Torus Lc) (Lie N))
  exact (h1.eventually (ge_mem_nhds hr')).mono fun A hA f => absSU_Vs_le hN hA f

theorem contDiffAt_bch0 (hN : 0 < N) (hR : Rad K W Lc H δ C) (hT : CritT K (W 0) Lc r r' cH Ustar)
    (hrδ : 3 * C * r ≤ δ) (hr' : 0 < r') :
    ContDiffAt ℝ 6 (fun A : Field (Torus Lc) (Lie N) => Bch ((0 : Fld K Lc), Lf K Ustar A)) 0 ∧
      ‖Bch ((0 : Fld K Lc), Lf K Ustar 0)‖ ≤ 2 * δ := by
  obtain ⟨n1, n2⟩ := norm_pair0 (B := (0 : Field (Torus Lc) (Lie N))) hN hR hT hrδ hr'
  rw [Lfull_zero'] at n1 n2
  have hp : ContDiffAt ℝ 6 (fun A : Field (Torus Lc) (Lie N) => ((0 : Fld K Lc), Lf K Ustar A)) 0 :=
    contDiffAt_const.prodMk (contDiffAt_Lf K Ustar hT.smooth 6)
  exact ⟨cdComp (hR.bch_smooth _ n1) hp rfl, n2⟩

theorem contDiffAt_Gc (hN : 0 < N) (hR : Rad K W Lc H δ C) (hT : CritT K (W 0) Lc r r' cH Ustar)
    (hrδ : 3 * C * r ≤ δ) (hr' : 0 < r') : ContDiffAt ℝ 6 (Gc K W Ustar) 0 := by
  obtain ⟨hb, n2⟩ := contDiffAt_bch0 hN hR hT hrδ hr'
  have hF := hR.phi_smooth (Bch ((0 : Fld K Lc), Lf K Ustar 0), (0 : Field (Torus Lc) (Lie N)))
    (by rw [Prod.norm_def]; simpa using n2)
  have h1 := cdComp hF (hb.prodMk contDiffAt_id) rfl
  refine h1.congr_of_eventuallyEq ((eventually_small hN hr').mono fun A hA => ?_)
  have := gfun_eq hR hT hrδ hA
  rw [Lfull_one, one_smul] at this
  show Gc K W Ustar A = Fphi K (W 0) Lc (Bch (0, Lf K Ustar A), A)
  rw [← this]
  simp [gfun, Gc, U0, Vs]

theorem contDiffAt_Wc (hN : 0 < N) (hR : Rad K W Lc H δ C) (hT : CritT K (W 0) Lc r r' cH Ustar)
    (hrδ : 3 * C * r ≤ δ) (hr' : 0 < r') (h : Fin (q + 1)) : ContDiffAt ℝ 6 (Wc K W Ustar h) 0 := by
  obtain ⟨hb, n2⟩ := contDiffAt_bch0 hN hR hT hrδ hr'
  have h1 := cdComp (hR.psi_smooth h _ n2) hb rfl
  refine h1.congr_of_eventuallyEq ((eventually_small hN hr').mono fun A hA => ?_)
  have := wfun_eq hR hT hrδ hA h
  rw [Lfull_one] at this
  show Wc K W Ustar h A = psiW (W h).toLocalTerms (Bch (0, Lf K Ustar A))
  rw [← this]
  simp [wfun, Wc, U0, Vs]

end YMFlow.M2.Proofs.FixedField.S1
