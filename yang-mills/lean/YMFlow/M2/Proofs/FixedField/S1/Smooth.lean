module

public import YMFlow.M2.Proofs.FixedField.S1.Sigma
public import YMFlow.M2.Proofs.FixedField.S1.LSmooth

/-!
# l.fixedfield, Step 1: `F0`, `F1`, `W_h` differences near `0` are the flat models `G0`, `Gh`, `GJ`

`G0(σ,a) = Fphi(Bch(ιa, L(σ)), σB) - Fphi(Bch(0, L(σ)), σB)`, `Gh(σ,a) = ψ_h(Bch(ιa, L(σ))) - ψ_h(Bch(0, L(σ)))`,
`GJ(σ,a) = Σ_f log(J((ιa)_f)/J(0))`; they are `C⁶` at `0` and agree with `F0`, `Wd h` near every point
of a neighbourhood of `0`.
-/

@[expose] public section

noncomputable section

open scoped Topology
open Filter Metric

open YMFlow.Lib.SUChart (coordE)
open YMFlow.Lib.Taylor (Fphi)

namespace YMFlow.M2.Proofs.FixedField.S1

variable {N : ℕ} {ε c : ℝ} {Cj : ℕ → ℝ}

variable (K : Construction N ε) {q : ℕ} (W : Fin (q + 1) → LocalAction N c Cj) {Lc : ℕ+}
  (Ustar : Field (Torus Lc) (SU N) → Field (Torus (K.fineSide Lc)) (SU N)) (B : Field (Torus Lc) (Lie N))
  (H : HaarChart N)

/-- The flat model of `F0`. -/
def G0 (p : ℝ × FE K Lc) : ℝ :=
  Fphi K (W 0) Lc (Bch (iotaF K Lc p.2, Lfull K Ustar B p.1), p.1 • B) -
    Fphi K (W 0) Lc (Bch (0, Lfull K Ustar B p.1), p.1 • B)

/-- The flat model of `Wd h`. -/
def Gh (h : Fin (q + 1)) (p : ℝ × FE K Lc) : ℝ :=
  psiW (W h).toLocalTerms (Bch (iotaF K Lc p.2, Lfull K Ustar B p.1)) -
    psiW (W h).toLocalTerms (Bch (0, Lfull K Ustar B p.1))

variable {K W Ustar B H} {δ C r r' cH : ℝ}

theorem eventually_rep (hr : 0 < r) (hr' : 0 < r') :
    ∀ᶠ p in 𝓝 (0 : ℝ × FE K Lc), |p.1| * ‖B‖ ≤ r' ∧ ‖iotaF K Lc p.2‖ ≤ 3 * r := by
  have h1 : Tendsto (fun p : ℝ × FE K Lc => |p.1| * ‖B‖) (𝓝 0) (𝓝 0) := by
    have hc : Continuous (fun p : ℝ × FE K Lc => |p.1| * ‖B‖) :=
      (continuous_abs.comp continuous_fst).mul continuous_const
    simpa using hc.tendsto (0 : ℝ × FE K Lc)
  have h2 : Tendsto (fun p : ℝ × FE K Lc => ‖iotaF K Lc p.2‖) (𝓝 0) (𝓝 0) := by
    have hc : Continuous (fun p : ℝ × FE K Lc => ‖iotaF K Lc p.2‖) :=
      ((iotaF K Lc).continuous.comp continuous_snd).norm
    simpa using hc.tendsto (0 : ℝ × FE K Lc)
  exact (h1.eventually (ge_mem_nhds hr')).and (h2.eventually (ge_mem_nhds (by linarith)))

theorem F0_eventuallyEq (hN : 0 < N) (hR : Rad K W Lc H δ C) (hT : CritT K (W 0) Lc r r' cH Ustar)
    (hrδ : 3 * C * r ≤ δ) (hr : 0 < r) (hr' : 0 < r') :
    ∀ᶠ p in 𝓝 (0 : ℝ × FE K Lc), F0 K W Ustar B =ᶠ[𝓝 p] G0 K W Ustar B := by
  refine (eventually_rep (B := B) hr hr').eventually_nhds.mono fun p hp => hp.mono fun x hx => ?_
  exact F0_eq hR hT hrδ (fun f => absSU_Vs_le hN hx.1 f) hx.2

theorem Wd_eventuallyEq (hN : 0 < N) (hR : Rad K W Lc H δ C) (hT : CritT K (W 0) Lc r r' cH Ustar)
    (hrδ : 3 * C * r ≤ δ) (hr : 0 < r) (hr' : 0 < r') (h : Fin (q + 1)) :
    ∀ᶠ p in 𝓝 (0 : ℝ × FE K Lc), Wd K W Ustar B h =ᶠ[𝓝 p] Gh K W Ustar B h := by
  refine (eventually_rep (B := B) hr hr').eventually_nhds.mono fun p hp => hp.mono fun x hx => ?_
  exact Wd_eq hR hT hrδ (fun f => absSU_Vs_le hN hx.1 f) hx.2 h

/-- `p ↦ (ιa, L(σ))` and `p ↦ (0, L(σ))` are smooth at `0`. -/
theorem contDiffAt_pairs (hT : CritT K (W 0) Lc r r' cH Ustar) (n : ℕ) :
    ContDiffAt ℝ n (fun p : ℝ × FE K Lc => (iotaF K Lc p.2, Lfull K Ustar B p.1)) 0 ∧
    ContDiffAt ℝ n (fun p : ℝ × FE K Lc => ((0 : Fld K Lc), Lfull K Ustar B p.1)) 0 := by
  have hL : ContDiffAt ℝ n (fun p : ℝ × FE K Lc => Lfull K Ustar B p.1) 0 :=
    (contDiffAt_Lfull K Ustar B hT.smooth n).comp (0 : ℝ × FE K Lc) contDiffAt_fst
  have hι : ContDiffAt ℝ n (fun p : ℝ × FE K Lc => iotaF K Lc p.2) 0 :=
    ((iotaF K Lc).contDiff.comp contDiff_snd).contDiffAt
  exact ⟨hι.prodMk hL, (contDiffAt_const (c := (0 : Fld K Lc))).prodMk hL⟩

theorem norm_pair0 (hN : 0 < N) (hR : Rad K W Lc H δ C) (hT : CritT K (W 0) Lc r r' cH Ustar)
    (hrδ : 3 * C * r ≤ δ) (hr' : 0 < r') :
    ‖(((0 : Fld K Lc), Lfull K Ustar B 0) : Fld K Lc × Fld K Lc)‖ ≤ 2 * δ ∧
      ‖Bch ((0 : Fld K Lc), Lfull K Ustar B 0)‖ ≤ 2 * δ := by
  have hσ : ∀ f, absSU (Vs B 0 f) ≤ r' := fun f => absSU_Vs_le hN (by simpa using hr'.le) f
  have h0 : ‖iotaF K Lc (0 : FE K Lc)‖ ≤ 3 * r := by
    rw [map_zero, norm_zero]; linarith [(norm_nonneg _).trans (Lfull_norm hR hT hrδ hσ)]
  have h1 := rep_ok hR hT hrδ hσ h0
  rw [map_zero] at h1
  refine ⟨h1, (hR.bch_norm_le h1).trans ?_⟩
  have hL := Lfull_norm hR hT hrδ hσ
  have hr : 0 ≤ r := (norm_nonneg _).trans hL
  have hC := hR.one_le_C
  have : ‖(((0 : Fld K Lc), Lfull K Ustar B 0) : Fld K Lc × Fld K Lc)‖ ≤ r := by
    rw [Prod.norm_def]; exact max_le (by simpa using hr) hL
  nlinarith [hR.δ_pos, norm_nonneg (((0 : Fld K Lc), Lfull K Ustar B 0) : Fld K Lc × Fld K Lc)]

theorem cdComp {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] {n : WithTop ℕ∞}
    {g : Y → Z} {f : X → Y} {x : X} {y : Y} (hg : ContDiffAt ℝ n g y) (hf : ContDiffAt ℝ n f x)
    (h : f x = y) : ContDiffAt ℝ n (fun z => g (f z)) x := by
  subst h; exact hg.comp x hf

theorem contDiffAt_bchs (hN : 0 < N) (hR : Rad K W Lc H δ C) (hT : CritT K (W 0) Lc r r' cH Ustar)
    (hrδ : 3 * C * r ≤ δ) (hr' : 0 < r') :
    ContDiffAt ℝ 6 (fun p : ℝ × FE K Lc => Bch (iotaF K Lc p.2, Lfull K Ustar B p.1)) 0 ∧
    ContDiffAt ℝ 6 (fun p : ℝ × FE K Lc => Bch ((0 : Fld K Lc), Lfull K Ustar B p.1)) 0 := by
  obtain ⟨hp1, hp2⟩ := contDiffAt_pairs (B := B) hT 6
  obtain ⟨n1, -⟩ := norm_pair0 (B := B) hN hR hT hrδ hr'
  exact ⟨cdComp (hR.bch_smooth _ n1) hp1 (by simp), cdComp (hR.bch_smooth _ n1) hp2 (by simp)⟩

theorem contDiffAt_G0 (hN : 0 < N) (hR : Rad K W Lc H δ C) (hT : CritT K (W 0) Lc r r' cH Ustar)
    (hrδ : 3 * C * r ≤ δ) (hr' : 0 < r') : ContDiffAt ℝ 6 (G0 K W Ustar B) 0 := by
  obtain ⟨hb1, hb2⟩ := contDiffAt_bchs (B := B) hN hR hT hrδ hr'
  obtain ⟨-, n2⟩ := norm_pair0 (B := B) hN hR hT hrδ hr'
  have hs : ContDiffAt ℝ 6 (fun p : ℝ × FE K Lc => p.1 • B) 0 := contDiffAt_fst.smul contDiffAt_const
  have hF := hR.phi_smooth (Bch ((0 : Fld K Lc), Lfull K Ustar B 0), (0 : Field (Torus Lc) (Lie N)))
    (by rw [Prod.norm_def]; simpa using n2)
  exact (cdComp hF (hb1.prodMk hs) (by simp)).sub (cdComp hF (hb2.prodMk hs) (by simp))

theorem contDiffAt_Gh (hN : 0 < N) (hR : Rad K W Lc H δ C) (hT : CritT K (W 0) Lc r r' cH Ustar)
    (hrδ : 3 * C * r ≤ δ) (hr' : 0 < r') (h : Fin (q + 1)) : ContDiffAt ℝ 6 (Gh K W Ustar B h) 0 := by
  obtain ⟨hb1, hb2⟩ := contDiffAt_bchs (B := B) hN hR hT hrδ hr'
  obtain ⟨-, n2⟩ := norm_pair0 (B := B) hN hR hT hrδ hr'
  have hψ := hR.psi_smooth h _ n2
  exact (cdComp hψ hb1 (by simp)).sub (cdComp hψ hb2 (by simp))

theorem contDiffAt_logJ (H : HaarChart N) (f : FreeT K.b (K.fineSide Lc)) (n : ℕ) :
    ContDiffAt ℝ n (fun p : ℝ × FE K Lc => Real.log (H.J (coordE _ N p.2 f) / H.J 0)) 0 := by
  have hJ0 : 0 < H.J 0 := H.J_pos 0 (mem_ball_self H.r_pos)
  have hJ : ContDiffAt ℝ n H.J 0 :=
    (H.J_smooth.contDiffAt (ball_mem_nhds 0 H.r_pos)).of_le (WithTop.coe_le_coe.2 le_top)
  have hl : ContDiffAt ℝ n (fun p : ℝ × FE K Lc => iotaF K Lc p.2 f.1) 0 :=
    (((ContinuousLinearMap.proj f.1).comp ((iotaF K Lc).comp
      (ContinuousLinearMap.snd ℝ ℝ (FE K Lc)))).contDiff).contDiffAt
  have h1 : ContDiffAt ℝ n (fun p : ℝ × FE K Lc => H.J (iotaF K Lc p.2 f.1)) 0 :=
    cdComp hJ hl (by simp)
  have h2 := (h1.div_const (H.J 0)).log (by simp [hJ0.ne'])
  refine h2.congr_of_eventuallyEq (Eventually.of_forall fun p => ?_)
  simp only [iotaF_free]

theorem smooth_F0 (hN : 0 < N) (hR : Rad K W Lc H δ C) (hT : CritT K (W 0) Lc r r' cH Ustar)
    (hrδ : 3 * C * r ≤ δ) (hr : 0 < r) (hr' : 0 < r') : ContDiffAt ℝ 5 (F0 K W Ustar B) 0 :=
  ((contDiffAt_G0 hN hR hT hrδ hr').of_le (by norm_num)).congr_of_eventuallyEq
    (F0_eventuallyEq hN hR hT hrδ hr hr').self_of_nhds

theorem smooth_Wd (hN : 0 < N) (hR : Rad K W Lc H δ C) (hT : CritT K (W 0) Lc r r' cH Ustar)
    (hrδ : 3 * C * r ≤ δ) (hr : 0 < r) (hr' : 0 < r') (h : Fin (q + 1)) :
    ContDiffAt ℝ 6 (Wd K W Ustar B h) 0 :=
  (contDiffAt_Gh hN hR hT hrδ hr' h).congr_of_eventuallyEq
    (Wd_eventuallyEq hN hR hT hrδ hr hr' h).self_of_nhds

theorem smooth_F1 (hN : 0 < N) (hR : Rad K W Lc H δ C) (hT : CritT K (W 0) Lc r r' cH Ustar)
    (hrδ : 3 * C * r ≤ δ) (hr : 0 < r) (hr' : 0 < r') : ContDiffAt ℝ 3 (F1 K W Ustar B H) 0 := by
  have e : F1 K W Ustar B H = fun p =>
      ∑ h ∈ Finset.univ.filter (fun h : Fin (q + 1) => (h : ℕ) = 1), Wd K W Ustar B h p -
        ∑ f, Real.log (H.J (coordE _ N p.2 f) / H.J 0) := rfl
  rw [e]
  exact (ContDiffAt.sum fun h _ => (smooth_Wd hN hR hT hrδ hr hr' h).of_le (by norm_num)).sub
    (ContDiffAt.sum fun f _ => contDiffAt_logJ H f 3)

end YMFlow.M2.Proofs.FixedField.S1
