module

public import YMFlow.M2.Proofs.FixedField.S4.WLoc
public import YMFlow.Lib.Misc.Misc12

/-!
# l.fixedfield, helper: the Taylor coefficients of one term of `𝒦`

For `F` depending on the links of a finite `S` with `Γ = Gc F S 1` smooth at `0`, the function
`h(t) = ∂_{u_g}∂_{u'_{g'}} F(exp(·) exp(tA))` (`hcurve`) is near `0` the function `Φ(t A|_S)`,
`Φ(v) = D²Γ(0, v)[β]` (`hcurve_eq`). So `[tⁿ]h = (n!)⁻¹ D^{n+2}Γ(0)[(0, A|_S)ⁿ, β]`; expanding `A|_S` over the links of
`S` and reading every term as `D^{n+2}(phiD F tdirsZ)(0)` gives (`faa`)
`[tⁿ]h = (n!)⁻¹ Σ_{fs ∈ Sⁿ} Λ(derivForm F S)(L0Z g g' fs, tdirsZ g g' u u' fs (A ∘ fs))` (`taylor_term`).
-/

@[expose] public section

noncomputable section

open scoped Topology
open Filter

open YMFlow.Lib.Misc (taylorCoeff_congr)
open YMFlow.Lib.Taylor (Gc iteratedDeriv_line iteratedFDeriv_comp_clm_at)

namespace YMFlow.M2.Proofs.FixedField.S4

open YMFlow

variable {N : ℕ}

/-- `t ↦ ∂_{u_g}∂_{u'_{g'}} F(exp(·) exp(tA))` at `0`. -/
def hcurve (F : Field ℤ (SU N) → ℝ) (g g' : Link ℤ) (u u' : Lie N) (A : Field ℤ (Lie N)) (t : ℝ) : ℝ :=
  dirDeriv (fun A' => F (expMul A' (expMul (t • A) 1))) 0 ![g, g'] ![u, u']

/-- The two coarse directions in the coordinates of `S`. -/
def βS (S : Finset (Link ℤ)) (g g' : Link ℤ) (u u' : Lie N) : Fin 2 → (S → Lie N) × (S → Lie N) :=
  ![(Lib.Misc.rT S (atLink g u), 0), (Lib.Misc.rT S (atLink g' u'), 0)]

variable {F : Field ℤ (SU N) → ℝ} {S : Finset (Link ℤ)}

theorem hcurve_eq (hd : DependsOn F (S : Set (Link ℤ))) {t : ℝ} (g g' : Link ℤ) (u u' : Lie N)
    (A : Field ℤ (Lie N)) (hC : ContDiffAt ℝ 2 (Gc F S 1) (0, t • Lib.Misc.rT S A)) :
    hcurve F g g' u u' A t =
      fderiv ℝ (fderiv ℝ (Gc F S 1)) (0, t • Lib.Misc.rT S A) (βS S g g' u u' 0) (βS S g g' u u' 1) := by
  set c : (S → Lie N) × (S → Lie N) := (0, t • Lib.Misc.rT S A) with hc
  set β := βS S g g' u u' with hβ
  let L2 : (Fin 2 → ℝ) →L[ℝ] (S → Lie N) × (S → Lie N) := ∑ i, (ContinuousLinearMap.proj i).smulRight (β i)
  have hL2 : ∀ τ, L2 τ = ∑ i, τ i • β i := fun τ => by
    simp only [L2, FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.proj_apply]
  have hs : ∀ i, L2 (Pi.single i 1) = β i := fun i => by
    rw [hL2]
    simp [Pi.single_apply]
  have hfun : (fun τ : Fin 2 → ℝ =>
      F (expMul (0 + ∑ i, τ i • atLink (![g, g'] i) (![u, u'] i)) (expMul (t • A) 1))) =
      (fun z => Gc F S 1 (z + c)) ∘ L2 := by
    funext τ
    rw [Function.comp_apply, F_eq_Gc hd, hL2]
    congr 1
    refine Prod.ext ?_ ?_ <;> funext l <;> simp [Lib.Misc.rT, hβ, βS, hc, Fin.sum_univ_two]
  have h1 : ContDiffAt ℝ 2 (Gc F S 1) ((fun z => z + c) (L2 0)) := by
    simpa using hC
  have hC' : ContDiffAt ℝ 2 (fun z => Gc F S 1 (z + c)) (L2 0) :=
    ContDiffAt.comp (g := Gc F S 1) (f := fun z => z + c) (L2 0) h1 (contDiffAt_id.add contDiffAt_const)
  unfold hcurve dirDeriv
  show iteratedFDeriv ℝ 2 (fun τ : Fin 2 → ℝ =>
      F (expMul (0 + ∑ i, τ i • atLink (![g, g'] i) (![u, u'] i)) (expMul (t • A) 1))) 0
      (fun i => Pi.single i 1) = _
  rw [hfun, iteratedFDeriv_comp_clm_at L2 hC' le_rfl, map_zero, iteratedFDeriv_comp_add_right, zero_add,
    ContinuousMultilinearMap.compContinuousLinearMap_apply, iteratedFDeriv_two_apply]
  simp only [hs]

/-- **The Taylor coefficients of one term.** -/
theorem taylor_term (hd : DependsOn F (S : Set (Link ℤ))) (hG : ∀ k : ℕ, ContDiffAt ℝ k (Gc F S 1) 0)
    (g g' : Link ℤ) (u u' : Lie N) (A : Field ℤ (Lie N)) (n : ℕ) :
    taylorCoeff n (hcurve F g g' u u' A) = (n.factorial : ℝ)⁻¹ *
      ∑ fs ∈ Fintype.piFinset (fun _ : Fin n => S),
        Lam (fun k ls Zs => derivForm F S k ls Zs) (L0Z g g' fs) (tdirsZ g g' u u' fs fun i => A (fs i)) := by
  set Γ := Gc F S 1 with hΓ
  set β := βS S g g' u u' with hβ
  set w := Lib.Misc.rT S A with hwdef
  have hΓn : ContDiffAt ℝ ((n + 2 : ℕ) : WithTop ℕ∞) Γ 0 := hG (n + 2)
  set Φ : (S → Lie N) → ℝ := fun v => fderiv ℝ (fderiv ℝ Γ) (0, v) (β 0) (β 1) with hΦ
  obtain ⟨s, hs, hso, h0s⟩ :=
    eventually_nhds_iff.1 (hΓn.eventually (fun h => ENat.coe_ne_top (n + 2) (WithTop.coe_injective h)))
  have hev2 : ∀ᶠ z in 𝓝 (0 : (S → Lie N) × (S → Lie N)), ContDiffAt ℝ 2 Γ z := by
    filter_upwards [hso.mem_nhds h0s] with z hz
    exact (hs z hz).of_le (by exact_mod_cast (by omega : 2 ≤ n + 2))
  have hline : Tendsto (fun t : ℝ => ((0 : S → Lie N), t • w)) (𝓝 0) (𝓝 0) := by
    have : Continuous (fun t : ℝ => ((0 : S → Lie N), t • w)) := by fun_prop
    have h := this.tendsto 0
    simp only [zero_smul] at h
    rwa [Prod.mk_zero_zero] at h
  have hev : hcurve F g g' u u' A =ᶠ[𝓝 0] fun t => Φ ((t - 0) • w) := by
    filter_upwards [hline.eventually hev2] with t ht
    rw [hcurve_eq hd g g' u u' A ht, sub_zero]
  -- `Φ` is smooth: `Φ(v) = D²Γ(0, v)[β]`
  have hΦs : ContDiffAt ℝ n Φ 0 := by
    have hI : ContDiffAt ℝ n (iteratedFDeriv ℝ 2 Γ) 0 := hΓn.iteratedFDeriv_right (by norm_cast)
    let I := ContinuousLinearMap.inr ℝ (S → Lie N) (S → Lie N)
    let ev := ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => (S → Lie N) × (S → Lie N)) ℝ ![β 0, β 1]
    have hfun : Φ = ev ∘ (iteratedFDeriv ℝ 2 Γ ∘ I) := by
      funext v
      simp only [hΦ, Function.comp_apply, ev, I, ContinuousMultilinearMap.apply, ContinuousLinearMap.coe_mk',
        LinearMap.coe_mk, AddHom.coe_mk, iteratedFDeriv_two_apply, ContinuousLinearMap.inr_apply]
      rfl
    have h0 : ContDiffAt ℝ n (iteratedFDeriv ℝ 2 Γ) (I 0) := by
      rw [map_zero]
      exact hI
    rw [hfun]
    exact ev.contDiff.contDiffAt.comp _ (h0.comp _ I.contDiff.contDiffAt)
  have hw : w = ∑ l ∈ S, Lib.Misc.rT S (atLink l (A l)) := by
    funext y
    simp only [hwdef, Lib.Misc.rT, Finset.sum_apply, atLink]
    rw [Finset.sum_eq_single (y : Link ℤ)]
    · simp
    · intro b _ hb
      simp [Ne.symm hb]
    · intro hy
      exact absurd y.2 hy
  rw [taylorCoeff_congr hev, taylorCoeff, iteratedDeriv_line hΦs w 0 le_rfl, div_eq_inv_mul]
  congr 1
  rw [hw, ContinuousMultilinearMap.map_sum_finset (iteratedFDeriv ℝ n Φ 0) (A := fun _ => S)
    (g := fun _ l => Lib.Misc.rT S (atLink l (A l)))]
  refine Finset.sum_congr rfl fun fs _ => ?_
  set e : Fin n → (S → Lie N) := fun i => Lib.Misc.rT S (atLink (fs i) (A (fs i))) with hedef
  set dirs := tdirsZ g g' u u' fs (fun i => A (fs i)) with hdirs
  set d : Fin (n + 2) → (S → Lie N) × (S → Lie N) := fun k => (Lib.Misc.rT S (dirs k).1, Lib.Misc.rT S (dirs k).2)
    with hddef
  have hdc : ∀ i : Fin n, d (Fin.castSucc (Fin.castSucc i)) = (0, e i) := by
    intro i
    simp [hddef, hdirs, tdirsZ, hedef, restr_zero]
  have hdn : d (Fin.castSucc (Fin.last n)) = β 0 := by
    simp [hddef, hdirs, tdirsZ, hβ, βS, restr_zero]
  have hdl : d (Fin.last (n + 1)) = β 1 := by
    simp [hddef, hdirs, tdirsZ, hβ, βS, restr_zero]
  let Lt : (Fin n → ℝ) →L[ℝ] (S → Lie N) := ∑ i, (ContinuousLinearMap.proj i).smulRight (e i)
  have hLt : ∀ t, Lt t = ∑ i, t i • e i := fun t => by
    simp only [Lt, FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.proj_apply]
  have hLts : ∀ i, Lt (Pi.single i 1) = e i := fun i => by
    rw [hLt]
    simp [Pi.single_apply]
  let Ld : (Fin (n + 2) → ℝ) →L[ℝ] (S → Lie N) × (S → Lie N) :=
    ∑ k, (ContinuousLinearMap.proj k).smulRight (d k)
  have hLd : ∀ σ, Ld σ = ∑ k, σ k • d k := fun σ => by
    simp only [Ld, FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.proj_apply]
  set Ψ : (Fin (n + 2) → ℝ) → ℝ := Γ ∘ Ld with hΨ
  have hΨs : ContDiffAt ℝ ((n + 2 : ℕ) : WithTop ℕ∞) Ψ 0 := by
    have h0 : ContDiffAt ℝ ((n + 2 : ℕ) : WithTop ℕ∞) Γ (Ld 0) := by
      rw [map_zero]
      exact hΓn
    exact h0.comp _ Ld.contDiff.contDiffAt
  have hLdj : ∀ t b, Ld (jn n t + bL n b) = ((0 : S → Lie N), Lt t) + (b.1 • β 0 + b.2 • β 1) := by
    intro t b
    rw [hLd, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    simp only [jbL_cc, jbL_n, jbL_last, hdc, hdn, hdl, hLt]
    rw [add_assoc]
    congr 1
    refine Prod.ext ?_ ?_ <;> simp [Prod.fst_sum, Prod.snd_sum]
  set e₁ : Fin (n + 2) → ℝ := Pi.single (Fin.castSucc (Fin.last n)) 1 with he₁
  set e₂ : Fin (n + 2) → ℝ := Pi.single (Fin.last (n + 1)) 1 with he₂
  have hj0 : ∀ t, Ld (jn n t) = ((0 : S → Lie N), Lt t) := fun t => by
    have h := hLdj t 0
    rwa [map_zero, add_zero, Prod.fst_zero, Prod.snd_zero, zero_smul, zero_smul, add_zero, add_zero] at h
  have he1 : Ld e₁ = β 0 := by
    have h := hLdj 0 (1, 0)
    rwa [map_zero, zero_add, bL_one_zero, map_zero, Prod.mk_zero_zero, zero_add, one_smul, zero_smul,
      add_zero] at h
  have he2 : Ld e₂ = β 1 := by
    have h := hLdj 0 (0, 1)
    rwa [map_zero, zero_add, bL_zero_one, map_zero, Prod.mk_zero_zero, zero_add, one_smul, zero_smul,
      zero_add] at h
  have key : ∀ t, Ld (jn n t) ∈ s → Φ (Lt t) = fderiv ℝ (fderiv ℝ Ψ) (jn n t) e₁ e₂ := by
    intro t ht
    have h2 : ContDiffAt ℝ 2 Γ (Ld (jn n t)) := (hs _ ht).of_le (by exact_mod_cast (by omega : 2 ≤ n + 2))
    have h3 : fderiv ℝ (fderiv ℝ Ψ) (jn n t) e₁ e₂ = iteratedFDeriv ℝ 2 Ψ (jn n t) ![e₁, e₂] := by
      rw [iteratedFDeriv_two_apply]
      rfl
    rw [h3, hΨ, iteratedFDeriv_comp_clm_at Ld h2 le_rfl, ContinuousMultilinearMap.compContinuousLinearMap_apply,
      iteratedFDeriv_two_apply]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, he1, he2, hj0, hΦ]
  have hjt : ∀ᶠ t in 𝓝 (0 : Fin n → ℝ), Ld (jn n t) ∈ s := by
    have hcont : Continuous (fun t : Fin n → ℝ => Ld (jn n t)) := Ld.continuous.comp (jn n).continuous
    have h := hcont.tendsto 0
    simp only [map_zero] at h
    exact h.eventually (hso.mem_nhds h0s)
  have hEv : Φ ∘ Lt =ᶠ[𝓝 0] (fun σ => fderiv ℝ (fderiv ℝ Ψ) σ e₁ e₂) ∘ jn n := by
    filter_upwards [hjt] with t ht
    exact key t ht
  have hΦ0 : ContDiffAt ℝ n Φ (Lt 0) := by
    rw [map_zero]
    exact hΦs
  have hstep : iteratedFDeriv ℝ n Φ 0 (fun i => e i) =
      iteratedFDeriv ℝ (n + 2) Ψ 0 (fun i => Pi.single i 1) := by
    have h := iteratedFDeriv_comp_clm_at Lt hΦ0 le_rfl
    rw [map_zero] at h
    have h' := congrArg (fun M => M (fun i => Pi.single i 1)) h
    simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply, hLts] at h'
    rw [← h', (hEv.iteratedFDeriv ℝ n).eq_of_nhds]
    exact iter_mixed' Ψ hΨs
  rw [hstep]
  have hphi : phiD F dirs = Ψ := by
    funext σ
    rw [hΨ, Function.comp_apply, phiD, F_eq_Gc hd, hLd, restr_sum, restr_sum]
    show Gc F S 1 _ = Gc F S 1 _
    congr 1
    refine Prod.ext ?_ ?_
    · rw [Prod.fst_sum]
      rfl
    · rw [Prod.snd_sum]
      rfl
  have hfaa := faa F (L0Z g g' fs) dirs (tdirsZ_supp g g' u u' fs _) (contDiffAt_GLf hd (hG (n + 2)) _)
  rw [hphi] at hfaa
  rw [hfaa]
  have hJ : jetF F = fun k ls Zs => derivForm F S k ls Zs := by
    funext k ls Zs
    exact jetF_eq_derivForm hd (contDiffAt_chart (hG k)) ls Zs
  rw [hJ]

end YMFlow.M2.Proofs.FixedField.S4
