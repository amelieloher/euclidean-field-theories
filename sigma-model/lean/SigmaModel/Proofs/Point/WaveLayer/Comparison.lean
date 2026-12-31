module

public import SigmaModel.Proofs.Point.WaveLayer.Compare
public import SigmaModel.Proofs.Point.WaveLayer.JoinAmbient
public import Mathlib.Analysis.Complex.ExponentialBounds

/-! RangeWave (L7411–L7416 and L7436–L7441), comparison of the full and regional waves. -/

public section

open MeasureTheory
open scoped ENNReal
namespace SigmaModel.WaveLayer

open FormCalc Bg

variable {n t w : ℕ} {β : ℝ} {μ : Measure (Config (Site t w) n)} [IsProbabilityMeasure μ]

local notation "Ω" => Config (Site t w) n
local notation "V" => RangeState μ
local notation "pair" => WithLp.toLp 2

omit [IsProbabilityMeasure μ] in
/-- The exterior energy dominates the squared norm of the scalar exterior gradient. -/
private theorem exterior_scalar_bound (I : Finset (Site t w)) (v : V) (e : ℝ)
    (he : RangeExteriorDerivative I v e) :
    ∃ d : FormL2 μ, pair (v.fst,d) ∈ partialGraph μ (I : Set (Site t w))ᶜ ∧
      ‖d‖ ≤ √e := by
  obtain ⟨d,hd,a,da,ha,hda,rfl⟩ := he
  refine ⟨d,hd,?_⟩
  calc
    ‖d‖ = √(‖d‖^2) := (Real.sqrt_sq (norm_nonneg d)).symm
    _ ≤ _ := by
      apply Real.sqrt_le_sqrt
      have hnon : 0 ≤ ∑ x : I, ∑ i : Fin n, ‖da x i‖ ^ 2 := by positivity
      linarith only [hnon]

private theorem exists_neighbours (I : Finset (Site t w)) :
    ∃ N : Finset (Site t w), (N : Set (Site t w)) = exteriorNeighbours I := by
  classical
  refine ⟨((I.biUnion fun x => Finset.univ.biUnion fun i : Fin 2 =>
    {x + step t w i, x - step t w i}).filter (· ∉ I)), ?_⟩
  ext y
  simp only [Finset.coe_filter, Finset.mem_biUnion, Finset.mem_univ, true_and,
    Finset.mem_insert, Finset.mem_singleton, Set.mem_ofPred_eq, exteriorNeighbours]
  constructor
  · rintro ⟨⟨x,hx,i,h | h⟩,hy⟩
    · exact ⟨hy,x,hx,i,Or.inl h⟩
    · exact ⟨hy,x,hx,i,Or.inr (by rw [h]; abel)⟩
  · rintro ⟨hy,x,hx,i,h | h⟩
    · exact ⟨⟨x,hx,i,Or.inl h⟩,hy⟩
    · exact ⟨⟨x,hx,i,Or.inr (by rw [h]; abel)⟩,hy⟩

omit [IsProbabilityMeasure μ] in
private theorem support_mono {A I : Finset (Site t w)} (hAI : A ⊆ I)
    (f : FunL2 μ) (hf : RangeSupported A f) : RangeSupported I f := by
  obtain ⟨F,hF,he⟩ := hf
  exact ⟨fun q => F fun x => q ⟨x,hAI x.property⟩,
    hF.comp (Measurable.of_eval fun _ => measurable_pi_apply _), he⟩

private theorem abs_uIcc {r T : ℝ} (hr : r ∈ Set.uIcc 0 T) : |r| ≤ |T| := by
  rcases le_total 0 T with h | h
  · rw [Set.uIcc_of_le h] at hr
    rw [abs_of_nonneg hr.1, abs_of_nonneg h]
    exact hr.2
  · rw [Set.uIcc_of_ge h] at hr
    rw [abs_of_nonpos hr.2, abs_of_nonpos h]
    linarith [hr.1]

private theorem regional_action (hn : 2 ≤ n) (hμ : IsGibbsLaw β μ)
    (I J : Finset (Site t w))
    (hGI : Spectrum.IsClosedGraph (partialGraph μ (I : Set _)))
    (hGE : Spectrum.IsClosedGraph (partialGraph μ (I : Set (Site t w))ᶜ))
    (f k : FunL2 μ) (a d : FormL2 μ) (hd : pair (f,d) ∈ partialGraph μ (I : Set _))
    (ha : GraphAdjoint (partialGraph μ (I : Set _)) a k)
    (hmask : siteMask (I : Set _) a = a)
    (hlocal : RangeSupported J f)
    (e : FormL2 μ) (he : pair (f,e) ∈ partialGraph μ (I : Set (Site t w))ᶜ)
    (M : ℝ) (hM : ‖e‖ ≤ M) :
    ∃ b : V, pair (f,b.snd) ∈ gradGraph μ ∧
      GraphAdjoint (gradGraph μ) a b.fst ∧ ‖pair (k,d)-b‖ ≤ M := by
  have hfull : pair (f,d+e) ∈ gradGraph μ :=
    @join_local n t w β μ _ hn hμ J (I : Set (Site t w)) hGI hGE f hlocal d e hd he
  have hA : GraphAdjoint (gradGraph μ) a k :=
    @partial_adjoint_full (Site t w) _ _ _ n μ _ (I : Set (Site t w)) a k hmask ha
  refine ⟨pair (k,d+e), hfull, hA, ?_⟩
  exact (norm_pair_change k d e).le.trans hM

/-- Strong solution comparison, using the local scalar gradient sum and the exterior error. -/
private theorem compare_local_domain (hn : 2 ≤ n) (hμ : IsGibbsLaw β μ)
    (I J : Finset (Site t w))
    (hG : Spectrum.IsClosedGraph (gradGraph μ))
    (hGI : Spectrum.IsClosedGraph (partialGraph μ (I : Set _)))
    (hGE : Spectrum.IsClosedGraph (partialGraph μ (I : Set (Site t w))ᶜ))
    (W WI : ℝ → V →L[ℂ] V) (hW : IsWaveGroup (gradGraph μ) W)
    (hWI : IsWaveGroup (partialGraph μ (I : Set _)) WI)
    (f : FunL2 μ) (d : FormL2 μ) (hd : pair (f,d) ∈ partialGraph μ (I : Set _))
    (T M : ℝ)
    (hlocal : ∀ s ∈ Set.uIcc 0 T, RangeSupported J (WI s (pair (f,0))).fst)
    (hexterior : ∀ s ∈ Set.uIcc 0 T, ∃ e : FormL2 μ,
      pair ((WI s (pair (f,0))).fst,e) ∈ partialGraph μ (I : Set (Site t w))ᶜ ∧
      ‖e‖ ≤ M) :
    ‖W T (pair (f,0))-WI T (pair (f,0))‖ ≤ |T| *M := by
  let x : V := pair (f,0)
  let y : V := pair (0,d)
  let z : ℝ → V := fun s => WI s x
  let dz : ℝ → V := fun s => WI s y
  have hzero : GraphAdjoint (partialGraph μ (I : Set _)) (0 : FormL2 μ)
      (0 : FunL2 μ) := fun p hp => by simp
  have hz (s : ℝ) : HasDerivAt z (Complex.I • dz s) s :=
    hWI.deriv _ _ _ _ hd hzero s
  have herr (s : ℝ) (hs : s ∈ Set.uIcc 0 T) : ∃ a : V,
      pair ((z s).fst,a.snd) ∈ gradGraph μ ∧
      GraphAdjoint (gradGraph μ) (z s).snd a.fst ∧ ‖dz s-a‖ ≤ M := by
    have hp : pair ((z s).fst,(dz s).snd) ∈ partialGraph μ (I : Set _) ∧
        GraphAdjoint (partialGraph μ (I : Set _)) (z s).snd (dz s).fst :=
      wave_preserves (E := FunL2 μ) (F := FormL2 μ) hGI hWI (x := x) (y := y) hd hzero s
    obtain ⟨e,he,hM⟩ := hexterior s hs
    obtain ⟨p,hp'⟩ := RangeWaveExact.proof n t w μ 1 one_pos I WI hGI hWI f s
    have hgraph : pair (p,(z s).snd) ∈ partialGraph μ (I : Set _) := by
      simpa [z,x,Real.sqrt_one] using hp'
    have hm : siteMask (I : Set (Site t w)) (z s).snd = (z s).snd := by
      exact partial_supported (ι := Site t w) (n := n) (μ := μ)
        (I : Set (Site t w)) (pair (p,(z s).snd)) hgraph
    have hout := regional_action (n := n) (t := t) (w := w) (μ := μ) (β := β) hn hμ I J hGI hGE
      (z s).fst (dz s).fst (z s).snd (dz s).snd hp.1 hp.2 hm (hlocal s hs) e he M hM
    have heq : pair ((dz s).fst,(dz s).snd) = dz s := rfl
    rwa [heq] at hout
  have h := wave_compare (E := FunL2 μ) (F := FormL2 μ) hG hW hz T M herr
  have h0 : z 0 = x := by simp [z,hWI.zero]
  rw [h0] at h
  exact h

private theorem compare_smooth (hpc : PartialGraphClosed.Stmt)
    (hloc : RangeWaveLocal.Stmt) (hext : RangeWaveExterior.Stmt)
    (hn : 3 ≤ n) (ht : t = 0 ∨ 3 ≤ t) (hw : w = 0 ∨ 3 ≤ w)
    (hβ : 0 < β) (hμ : IsGibbsLaw β μ) (A I : Finset (Site t w))
    (b : ℝ) (hb : 1 ≤ b) (hcol : RangeCollar A I b)
    (W WI : ℝ → V →L[ℂ] V) (hW : IsWaveGroup (gradGraph μ) W)
    (hWI : IsWaveGroup (partialGraph μ (I : Set _)) WI)
    (f : FunL2 μ) (hf : RangeSupported A f) (d : FormL2 μ) (hd : pair (f,d) ∈ gradGraph μ)
    (u : ℝ) (hu : |u| ≤ b/4) :
    ‖W (u/√β) (pair (f,0))-WI (u/√β) (pair (f,0))‖ ≤
      4 * u^2 * (Real.exp 1 / 4) ^ (2 * ⌈b⌉₊) * ‖f‖ := by
  obtain ⟨N,hN⟩ := exists_neighbours I
  let J := I ∪ N
  let K := (Real.exp 1 / 4) ^ (2 * ⌈b⌉₊)
  let M := 4*|u| *K*‖f‖ *√β
  let T := u/√β
  have hβs := Real.sqrt_pos.mpr hβ
  have H := hpc n t w (by omega) β μ hμ
  have hG : Spectrum.IsClosedGraph (gradGraph μ) := H.1 ▸ (H.2 Set.univ).1
  have hGI := (H.2 (I : Set _)).1
  have hGE := (H.2 (I : Set (Site t w))ᶜ).1
  have hdI := partial_mask Set.univ (I : Set _) (Set.subset_univ _) _ (H.1.symm ▸ hd)
  rw [maskPair_apply] at hdI
  change pair (f, siteMask (I : Set _) d) ∈ partialGraph μ (I : Set _) at hdI
  have hfI := support_mono hcol.1 f hf
  have hlocal (s : ℝ) (_ : s ∈ Set.uIcc 0 T) :
      RangeSupported J (WI s (pair (f,0))).fst := by
    have h := hloc n t w hn ht hw β hβ μ hμ I N hN WI hWI f hfI (s*√β)
    simpa [J, mul_div_cancel_right₀ _ hβs.ne'] using h.1
  have hexterior (s : ℝ) (hs : s ∈ Set.uIcc 0 T) :
      ∃ e : FormL2 μ,
        pair ((WI s (pair (f,0))).fst,e) ∈ partialGraph μ (I : Set (Site t w))ᶜ ∧
        ‖e‖ ≤ M := by
    have hs₁ := abs_uIcc hs
    have hs₂ : |s*√β| ≤ |u| := by
      rw [abs_mul, abs_of_pos hβs]
      apply (le_div_iff₀ hβs).mp
      simpa [T, abs_div, abs_of_pos hβs] using hs₁
    obtain ⟨e,he,hE⟩ := hext n t w hn ht hw β hβ μ hμ A I b hb hcol WI hWI f hf
      (s*√β) (hs₂.trans hu)
    rw [mul_div_cancel_right₀ _ hβs.ne'] at he
    obtain ⟨δ,hδ,hδnorm⟩ := exterior_scalar_bound I _ e he
    refine ⟨δ,hδ,hδnorm.trans ?_⟩
    apply (div_le_iff₀ hβs).mp
    refine hE.trans ?_
    dsimp only [M,K]
    gcongr
  have h := compare_local_domain (by omega) hμ I J hG hGI hGE W WI hW hWI f
    (siteMask (I : Set _) d) hdI T M hlocal hexterior
  refine h.trans_eq ?_
  dsimp only [T,M,K]
  rw [abs_div, abs_of_pos hβs]
  field_simp
  rw [← sq_abs u]
  ring

private theorem compare_arbitrary (hpc : PartialGraphClosed.Stmt)
    (hloc : RangeWaveLocal.Stmt) (hext : RangeWaveExterior.Stmt)
    (hn : 3 ≤ n) (ht : t = 0 ∨ 3 ≤ t) (hw : w = 0 ∨ 3 ≤ w)
    (hβ : 0 < β) (hμ : IsGibbsLaw β μ) (A I : Finset (Site t w))
    (b : ℝ) (hb : 1 ≤ b) (hcol : RangeCollar A I b)
    (W WI : ℝ → V →L[ℂ] V) (hW : IsWaveGroup (gradGraph μ) W)
    (hWI : IsWaveGroup (partialGraph μ (I : Set _)) WI)
    (f : FunL2 μ) (hf : RangeSupported A f) (u : ℝ) (hu : |u| ≤ b/4) :
    ‖W (u/√β) (pair (f,0))-WI (u/√β) (pair (f,0))‖ ≤
      4 * u^2 * (Real.exp 1 / 4) ^ (2 * ⌈b⌉₊) * ‖f‖ := by
  let K := 4*u^2*(Real.exp 1 / 4) ^ (2 * ⌈b⌉₊)
  have hK : 0 ≤ K := by positivity
  let P (g : FunL2 μ) := W (u/√β) (pair (g,0))-WI (u/√β) (pair (g,0))
  have hdiff (g : FunL2 μ) : ‖P f-P g‖ ≤ 2*‖f-g‖ := by
    have he : P f-P g = W (u/√β) (pair (f-g,0))-WI (u/√β) (pair (f-g,0)) := by
      dsimp [P]
      have hp : pair (f-g,(0 : FormL2 μ)) = pair (f,0)-pair (g,0) := by
        rw [← WithLp.toLp_sub]
        simp
      rw [hp, map_sub, map_sub]
      abel
    rw [he]
    refine (norm_sub_le _ _).trans_eq ?_
    rw [wave_norm hW, wave_norm hWI]
    simp [two_mul]
  change ‖P f‖ ≤ K*‖f‖
  apply le_of_forall_pos_le_add
  intro ε hε
  have hδ : 0 < ε/(K+2) := div_pos hε (by linarith)
  obtain ⟨g,d,happrox,hd,hg,_⟩ := supported_gradient_dense A f hf _ hδ
  have h := compare_smooth hpc hloc hext hn ht hw hβ hμ A I b hb hcol W WI hW hWI g hg d hd u hu
  have hnrm : ‖g‖ ≤ ‖f‖+‖g-f‖ := by
    calc
      _ = ‖f+(g-f)‖ := by congr 1; abel
      _ ≤ _ := norm_add_le _ _
  have hle : ‖P f‖ ≤ K*‖f‖+(K+2)*‖g-f‖ := by
    calc
      _ = ‖P g+(P f-P g)‖ := by congr 1; abel
      _ ≤ ‖P g‖+‖P f-P g‖ := norm_add_le _ _
      _ ≤ K*‖g‖+2*‖g-f‖ := by
        rw [norm_sub_rev g f]
        exact add_le_add h (hdiff g)
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hnrm hK]
  exact hle.trans (by nlinarith [(lt_div_iff₀ (show 0 < K+2 by linarith)).mp happrox])

/-- The collar exponential absorbs the two time factors, L7415 and L7438–L7439. -/
private theorem collar_exponential (b u : ℝ) (hb : 1 ≤ b) (hu : |u| ≤ b/4) :
    (4*u^2 + 4*|u|) * (Real.exp 1 / 4) ^ (2*⌈b⌉₊) ≤ 12 * Real.exp (-b/4) := by
  have h₁ : Real.exp 1 / 4 ≤ Real.exp (-1/4) := by
    have h := Real.add_one_le_exp (-1/4)
    linarith [Real.exp_one_lt_three]
  have hj : b ≤ (⌈b⌉₊ : ℝ) := Nat.le_ceil b
  have hK : (Real.exp 1 / 4) ^ (2*⌈b⌉₊) ≤ Real.exp (-b/2) := by
    calc
      _ ≤ Real.exp (-1/4) ^ (2*⌈b⌉₊) :=
        pow_le_pow_left₀ (by positivity) h₁ _
      _ = Real.exp ((2*⌈b⌉₊ : ℕ)*(-1/4 : ℝ)) := (Real.exp_nat_mul _ _).symm
      _ ≤ _ := by
        apply Real.exp_le_exp.mpr
        push_cast
        linarith
  have hpoly : 4*u^2 + 4*|u| ≤ 12*Real.exp (b/4) := by
    have hs := pow_le_pow_left₀ (abs_nonneg _) hu 2
    rw [sq_abs] at hs
    have hlin := Real.pow_div_factorial_le_exp (b/4) (by positivity) 1
    have hsq := Real.pow_div_factorial_le_exp (b/4) (by positivity) 2
    norm_num at hlin hsq
    nlinarith
  calc
    _ ≤ (12*Real.exp (b/4))*Real.exp (-b/2) := by
      gcongr
    _ = _ := by rw [mul_assoc, ← Real.exp_add]; congr 1; congr 1; ring

/-- Assembly of the full and regional waves from the exterior estimate. -/
theorem comparison_of (hpc : PartialGraphClosed.Stmt) (hloc : RangeWaveLocal.Stmt)
    (hext : RangeWaveExterior.Stmt) : RangeWave.Stmt := by
  refine ⟨12,1/4,by norm_num,by norm_num,?_⟩
  intro n t w hn ht hw β hβ μ _ hμ A I b hb hcol W WI hW hWI f hf u hu
  obtain ⟨e,he,hE⟩ := hext n t w hn ht hw β hβ μ hμ A I b hb hcol WI hWI f hf u hu
  refine ⟨e,he,?_⟩
  have hC := compare_arbitrary hpc hloc hext hn ht hw hβ hμ A I b hb hcol W WI hW hWI f hf u hu
  refine (add_le_add hC hE).trans ?_
  calc
    _ = (4*u^2+4*|u|)*(Real.exp 1 / 4)^(2*⌈b⌉₊)*‖f‖ := by ring
    _ ≤ 12*Real.exp (-b/4)*‖f‖ :=
      mul_le_mul_of_nonneg_right (collar_exponential b u hb hu) (norm_nonneg _)
    _ = _ := by rw [show -b/4 = -(1/4)*b by ring]

end SigmaModel.WaveLayer
