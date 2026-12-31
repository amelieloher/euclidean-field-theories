module

public import Phi44Eps.Statements.S5.LimitStatements
import Phi44Eps.Proofs.S5.GrowingSource.Influence
import Phi44Eps.Proofs.S5.GrowingSource.Main
import Phi44Eps.Proofs.S5.Limits.Parameters
import Phi44Eps.Proofs.S5.Limits.Torus
import Phi44Eps.Proofs.S5.SourceLimit.Decay
import Phi44Eps.Proofs.S5.SourceLimit.Family
import Phi44Eps.Proofs.S5.SourceLimit.Torus
import Phi44Eps.Proofs.S5.Sources.Decay
import Phi44Eps.Proofs.S5.Sources.KernelMoments
import Phi44Eps.Proofs.S5.Sources.Local
import Phi44Eps.Proofs.S5.Sources.Main

/-!
# Laws in a source converge, uniformly in the source and with the parameters

Paper `paper/phi44eps.tex`, line 1060. For sources `h_i → h` with `|h_i(x)| ≤ a(1+|x|)^p` and convergent parameters, the laws on `ℤ³` and on tori whose side tends to infinity converge to `E_{R,h}`
(`convergesLocally_of_sources`, with the uniform decay of the two-point function). The class of sources is compact for the convergence at every site, so convergence along every ultrafilter on the pairs `(i, h)`
gives the uniformity in the source.

* `sourcedLawsConverge`: the target.
-/

public section

open Finset MeasureTheory Filter
open scoped ENNReal Topology

namespace Phi44Eps.Proofs

namespace SourceLimit

variable {ι : Type} {l : Filter ι} {εs : ι → ℝ} {gs : ι → ℝ≥0∞} {lams : ι → ℝ} {Rs : ι → ℝ≥0∞} {ε : ℝ} {g : ℝ≥0∞} {lam : ℝ} {R : ℝ≥0∞}

/-- The common bound of the sources. -/
private noncomputable def growth (a : ℝ) (p : ℕ) : Field := fun x => |a| * (1 + siteNorm x) ^ p

private theorem abs_le_growth {a : ℝ} {p : ℕ} {h : Field} (hh : HasGrowth a p h) (x : Site) : |h x| ≤ growth a p x := by
  have hn : 0 ≤ siteNorm x := norm_nonneg _
  exact (hh x).trans (mul_le_mul_of_nonneg_right (le_abs_self a) (by positivity))

private theorem summable_growth {c : ℝ} (hc : 0 < c) (a : ℝ) (p : ℕ) : Summable fun x => Real.exp (-(c * siteNorm x)) * growth a p x :=
  ((summable_exp_mul_pow hc p).mul_left |a|).congr fun _ => mul_left_comm _ _ _

private theorem summable_sub {β B k k' : Field} (hβ : ∀ x, 0 ≤ β x) (hsum : Summable fun x => β x * B x) (hk : ∀ x, |k x| ≤ B x) (hk' : ∀ x, |k' x| ≤ B x) :
    Summable fun x => β x * |k x - k' x| := by
  refine Summable.of_nonneg_of_le (fun x => mul_nonneg (hβ x) (abs_nonneg _)) (fun x => ?_) (hsum.mul_left 2)
  have h1 := mul_le_mul_of_nonneg_left ((abs_sub (k x) (k' x)).trans (add_le_add (hk x) (hk' x))) (hβ x)
  linarith

/-- A source in the finite set `S` is a weight, on `ℤ³`. -/
private theorem cutLawTop_eq_tilted (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hgb : IsFerroParam g (-lam)) (hR : 0 < R) {S : Finset Site} {k : Field}
    (hk : ∀ x ∉ S, k x = 0) : cutLawTop ε g lam R k = (cutLawTop ε g lam R 0).tilted (linearSum S k) := by
  have hfin : (Function.support k).Finite := S.finite_toSet.subset fun x hx => by
    by_contra h
    exact hx (hk x h)
  have h1 := (sourceWeight.2 ε hε g lam R 0 k hgb hR (.inl (by simp)) hfin).2.2
  rw [zero_add] at h1
  rw [h1]
  exact congrArg _ (funext fun φ => tsum_eq_sum fun x hx => by rw [hk x hx, zero_mul])

/-- The influence of the source on the Laplace transform on `ℤ³`, for a two-point function with exponential decay. -/
private theorem abs_logL_lattice_sub_le (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hgb : IsFerroParam g (-lam)) (hR : 0 < R) {c C : ℝ}
    (hdec : ∀ x z : Site, pairMoment (cutLawTop ε g lam R 0) x z ≤ C * Real.exp (c * siteNorm z) * Real.exp (-(c * siteNorm x)))
    (s : Finset Site) (t : Field) {k k' : Field} (H : CutLawTopExists ε g lam R k) (H' : CutLawTopExists ε g lam R k')
    (hsum : Summable fun x : Site => Real.exp (-(c * siteNorm x)) * |k x - k' x|) :
    |logL (cutLawTop ε g lam R k) s t - logL (cutLawTop ε g lam R k') s t| ≤
      (∑ z ∈ s, |t z| * (C * Real.exp (c * siteNorm z))) * ∑' x : Site, Real.exp (-(c * siteNorm x)) * |k x - k' x| := by
  have hJ := Sources.isInteractionKernel_cut hε lam hR
  have hG := Sources.pairMoment_freeState_nonneg hgb hJ
  have hle (z x : Site) : pairMoment (freeState g (-lam) (interactionKernel ε lam (cutKernelTop ε R)) 0) x z * |k x - k' x| ≤
      C * Real.exp (c * siteNorm z) * (Real.exp (-(c * siteNorm x)) * |k x - k' x|) := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hdec x z) (abs_nonneg _)
  have hs (z : Site) := Summable.of_nonneg_of_le (fun x => mul_nonneg (hG x z) (abs_nonneg _)) (hle z) (hsum.mul_left (C * Real.exp (c * siteNorm z)))
  refine (GrowingSource.abs_log_laplace_sub_le hgb hJ H H' hs s t).trans ?_
  rw [sum_mul]
  refine sum_le_sum fun z _ => ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  rw [← tsum_mul_left]
  exact (hs z).tsum_le_tsum (hle z) (hsum.mul_left _)

/-- The parameters are eventually in the range of the constants of the decay. -/
private theorem eventually_range (h : ParamsConverge l εs gs lams Rs ε g lam R) (hRt : R < ⊤) (hχ : chiTop ε g lam R < ⊤) :
    ∀ᶠ i in l, Rs i < ⊤ ∧ (Rs i).toReal ≤ R.toReal + 1 ∧ chiTop (εs i) (gs i) (lams i) (Rs i) ≤ ENNReal.ofReal ((chiTop ε g lam R).toReal + 1) := by
  have hRs := h.2.2.2.2.1
  have hχC : chiTop ε g lam R < ENNReal.ofReal ((chiTop ε g lam R).toReal + 1) := (ENNReal.lt_ofReal_iff_toReal_lt hχ.ne).2 (lt_add_one _)
  have hlim : Tendsto (fun i => chiTop (εs i) (gs i) (lams i) (Rs i)) l (𝓝 (chiTop ε g lam R)) :=
    ((freeLawLimitsParameters ε g lam R hχ).1 ι l εs gs lams Rs h).2.2.1.2.1
  filter_upwards [hRs.eventually_lt_const hRt, ((ENNReal.tendsto_toReal hRt.ne).comp hRs).eventually_le_const (lt_add_one _),
    hlim.eventually_le_const hχC] with i h1 h2 h3
  exact ⟨h1, h2, h3⟩

/-- **Convergence of the laws in the sources `h_i → h`**, on `ℤ³` and on tori. -/
private theorem converges (h : ParamsConverge l εs gs lams Rs ε g lam R) (hRt : R < ⊤) (hχ : chiTop ε g lam R < ⊤) {a : ℝ} {p : ℕ} {hs : ι → Field} {k : Field}
    (hk : HasGrowth a p k) (hhs : ∀ᶠ i in l, HasGrowth a p (hs i)) (hlim : ∀ x, Tendsto (fun i => hs i x) l (𝓝 (k x))) :
    ConvergesLocally (fun i => cutLawTop (εs i) (gs i) (lams i) (Rs i) (hs i)) l (cutLawTop ε g lam R k) ∧
    ∀ (Ns : ι → ℕ) [∀ i, NeZero (Ns i)], Tendsto Ns l atTop →
      ConvergesLocally (fun i => torusFieldLaw (Ns i) (εs i) (gs i) (lams i) (Rs i) (hs i)) l (cutLawTop ε g lam R k) := by
  obtain ⟨hε, hgb, hR⟩ := h.2.1
  obtain ⟨-, -, hzero, hzero'⟩ := (freeLawLimitsParameters ε g lam R hχ).1 ι l εs gs lams Rs h
  obtain ⟨c, hc, C, hC, N₀, hdec⟩ := exists_pairMoment_decay (R.toReal + 1) ((chiTop ε g lam R).toReal + 1)
  have hev := h.1.and (eventually_range h hRt hχ)
  have hβ (x : Site) : 0 ≤ Real.exp (-(c * siteNorm x)) := (Real.exp_pos _).le
  have hsum := summable_growth hc a p
  have hB := abs_le_growth hk
  have hBs := hhs.mono fun i hi => abs_le_growth hi
  -- the laws at the limit parameters
  have hex {q : Field} (hq : ∀ x, |q x| ≤ growth a p x) := arbitraryFieldLattice ε hε g lam R q hgb hR (.inr ⟨hRt, hχ, |a|, p, hq⟩)
  have hEν (q : Field) (hq : ∀ x, |q x| ≤ growth a p x) := (hex hq).2.1
  have hWν (S : Finset Site) (q : Field) (_ : ∀ x, |q x| ≤ growth a p x) (hS : ∀ x ∉ S, q x = 0) := cutLawTop_eq_tilted hε hgb hR hS
  have hcut (q : Field) (hq : ∀ x, |q x| ≤ growth a p x) : ConvergesLocally (fun n => cutLawTop ε g lam R (cutSource n q)) atTop (cutLawTop ε g lam R q) :=
    (sourceContinuous ε hε g lam R hgb hR hRt hχ ℕ atTop (fun n => cutSource n q) q |a| p
      (.of_forall fun n x => (abs_cutSource_le n q x).trans (hq x)) hq (tendsto_cutSource q)).2
  refine ⟨?_, fun Ns _ hN => ?_⟩
  · -- the free states
    have hex' : ∀ᶠ i in l, ∀ q : Field, (∀ x, |q x| ≤ growth a p x) →
        CutLawTopExists (εs i) (gs i) (lams i) (Rs i) q ∧ HasExpMoments (cutLawTop (εs i) (gs i) (lams i) (Rs i) q) := hev.mono fun i hi q hq => by
      have h1 := arbitraryFieldLattice _ hi.1.1 _ _ _ q hi.1.2.1 hi.1.2.2 (.inr ⟨hi.2.1, hi.2.2.2.trans_lt ENNReal.ofReal_lt_top, |a|, p, hq⟩)
      exact ⟨h1.1, h1.2.1⟩
    refine convergesLocally_of_sources (μ := fun i q => cutLawTop (εs i) (gs i) (lams i) (Rs i) q) (ν := fun q => cutLawTop ε g lam R q) hβ hsum
      (hex'.mono fun i hi q hq => (hi q hq).2) (fun s t => ⟨∑ z ∈ s, |t z| * (C * Real.exp (c * siteNorm z)), ?_⟩) (fun S q _ hS => h.1.mono fun i hi => cutLawTop_eq_tilted hi.1 hi.2.1 hi.2.2 hS)
      hzero.1 hEν hWν hcut hB hBs hlim
    filter_upwards [hev, hex'] with i hi hi' q q' hq hq'
    exact abs_logL_lattice_sub_le hi.1.1 hi.1.2.1 hi.1.2.2 (hdec _ hi.1.1 _ _ _ hi.1.2.1 hi.1.2.2 hi.2.1 hi.2.2.1 hi.2.2.2).1 s t (hi' q hq).1 (hi' q' hq').1
      (summable_sub hβ hsum hq hq')
  · -- the laws on tori
    refine convergesLocally_of_sources (μ := fun i q => torusFieldLaw (Ns i) (εs i) (gs i) (lams i) (Rs i) q) (ν := fun q => cutLawTop ε g lam R q) hβ hsum
      (h.1.mono fun i hi q _ => hasExpMoments_torusFieldLaw hi.2.1.1 q) (fun s t => ⟨∑ z ∈ s, |t z| * (C * Real.exp (c * siteNorm z)), ?_⟩)
      (fun S q _ hS => (h.1.and (Limits.eventually_cube hN S)).mono fun i hi => torusFieldLaw_eq_tilted hi.1.2.1.1 hi.2 hS)
      (hzero' Ns hN).1 hEν hWν hcut hB hBs hlim
    filter_upwards [hev, Limits.eventually_cube hN s, hN.eventually_ge_atTop N₀] with i hi hcube hNi q q' hq hq'
    exact abs_logL_torus_sub_le hi.1.1 hi.1.2.1 hi.1.2.2 hC ((hdec _ hi.1.1 _ _ _ hi.1.2.1 hi.1.2.2 hi.2.1 hi.2.2.1 hi.2.2.2).2 (Ns i) hNi) hcube t q q'
      (summable_sub hβ hsum hq hq')

/-! ### Uniformity in the source -/

/-- The sources with a common bound are a compact set for the convergence at every site. -/
private theorem isCompact_hasGrowth (a : ℝ) (p : ℕ) : IsCompact {h : Field | HasGrowth a p h} := by
  refine (isCompact_univ_pi fun x : Site => isCompact_Icc (a := -(a * (1 + siteNorm x) ^ p)) (b := a * (1 + siteNorm x) ^ p)).of_isClosed_subset ?_ ?_
  · simp only [HasGrowth, Set.ofPred_forall]
    exact isClosed_iInter fun x => isClosed_le (by fun_prop) continuous_const
  · exact fun h hh x _ => abs_le.1 (hh x)

/-- A property that holds along every ultrafilter on the pairs `(i, h)`, `h` in a compact set `K`, holds eventually, uniformly in `K`. -/
private theorem eventually_forall {K : Set Field} (hK : IsCompact K) {P : ι → Field → Prop}
    (H : ∀ U : Ultrafilter (ι × Field), Tendsto Prod.fst (U : Filter (ι × Field)) l → (∀ᶠ q in (U : Filter (ι × Field)), q.2 ∈ K) → ∀ h ∈ K,
      Tendsto Prod.snd (U : Filter (ι × Field)) (𝓝 h) → ∀ᶠ q in (U : Filter (ι × Field)), P q.1 q.2) : ∀ᶠ i in l, ∀ h ∈ K, P i h := by
  suffices h0 : ∀ᶠ q in l ×ˢ 𝓟 K, P q.1 q.2 from eventually_prod_principal_iff.1 h0
  refine mem_iff_ultrafilter.2 fun U hU => ?_
  have h1 : Tendsto Prod.fst (U : Filter (ι × Field)) l := tendsto_fst.mono_left hU
  have h2 : Tendsto Prod.snd (U : Filter (ι × Field)) (𝓟 K) := tendsto_snd.mono_left hU
  obtain ⟨h, hh, hlim⟩ := isCompact_iff_ultrafilter_le_nhds.1 hK (U.map Prod.snd) h2
  exact H U h1 (tendsto_principal.1 h2) h hh hlim

private theorem paramsConverge_comp {κ : Type} {l' : Filter κ} {u : κ → ι} (hu : Tendsto u l' l) (h : ParamsConverge l εs gs lams Rs ε g lam R) :
    ParamsConverge l' (fun q => εs (u q)) (fun q => gs (u q)) (fun q => lams (u q)) (fun q => Rs (u q)) ε g lam R :=
  ⟨hu.eventually h.1, h.2.1, h.2.2.1.comp hu, h.2.2.2.1.comp hu, h.2.2.2.2.1.comp hu, fun hg => (h.2.2.2.2.2.1 hg).comp hu, fun hg => (h.2.2.2.2.2.2 hg).comp hu⟩

end SourceLimit

open SourceLimit

/-- **Convergence of the laws in a source** (line 1060), uniformly in the sources with `|h(x)| ≤ a(1+|x|)^p` and with convergent parameters. -/
theorem sourcedLawsConverge : Phi44Eps.SourcedLawsConverge.Stmt := by
  intro ε g lam R hRt hχ ι l εs gs lams Rs h a p s F hF hb
  obtain ⟨hε, hgb, hR⟩ := h.2.1
  -- the limit law is continuous in the source
  have hcont {κ : Type} {l' : Filter κ} {hs : κ → Field} {k : Field} (hhs : ∀ᶠ q in l', HasGrowth a p (hs q)) (hk : HasGrowth a p k)
      (hlim : ∀ x, Tendsto (fun q => hs q x) l' (𝓝 (k x))) := sourceContinuous ε hε g lam R hgb hR hRt hχ κ l' hs k a p hhs hk hlim
  refine ⟨fun k hk => ?_, fun η hη => ?_⟩
  · have h1 := hcont (l' := (atTop : Filter ℕ)) (hs := fun _ => k) (.of_forall fun _ => hk) hk fun x => tendsto_const_nhds
    exact ⟨h1.1, (h1.2 s F hF hb).1⟩
  have close {κ : Type} {l' : Filter κ} {μ : κ → Measure Field} {hs : κ → Field} {k : Field} (hhs : ∀ᶠ q in l', HasGrowth a p (hs q)) (hk : HasGrowth a p k)
      (hlim : ∀ x, Tendsto (fun q => hs q x) l' (𝓝 (k x))) (hμ : ConvergesLocally μ l' (cutLawTop ε g lam R k)) :
      ∀ᶠ q in l', Integrable (fun φ => F (restrictTo s φ)) (μ q) ∧
        |∫ φ, F (restrictTo s φ) ∂μ q - ∫ φ, F (restrictTo s φ) ∂cutLawTop ε g lam R (hs q)| ≤ η := by
    have h1 := ((hμ s F hF hb).2.2.sub ((hcont hhs hk hlim).2 s F hF hb).2.2).abs
    rw [sub_self, abs_zero] at h1
    exact (hμ s F hF hb).2.1.and (h1.eventually_le_const hη)
  refine ⟨eventually_forall (isCompact_hasGrowth a p) fun U hU hUK k hk hlim => ?_,
    fun Ns _ hN => eventually_forall (isCompact_hasGrowth a p) fun U hU hUK k hk hlim => ?_⟩
  · have hlim' (x : Site) := ((continuous_apply x).tendsto k).comp hlim
    exact close hUK hk hlim' (converges (paramsConverge_comp hU h) hRt hχ hk hUK hlim').1
  · have hlim' (x : Site) := ((continuous_apply x).tendsto k).comp hlim
    exact close hUK hk hlim' ((converges (paramsConverge_comp hU h) hRt hχ hk hUK hlim').2 (fun q => Ns q.1) (hN.comp hU))

end Phi44Eps.Proofs
