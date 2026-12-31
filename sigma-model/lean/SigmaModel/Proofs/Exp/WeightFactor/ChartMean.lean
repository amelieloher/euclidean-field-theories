module

public import SigmaModel.Proofs.Exp.WeightFactor.RegularChart

/-! # The common-regional Gaussian mean has a uniform jet modulus (L7073–L7078). -/

public section

namespace SigmaModel.WeightFactor.RegularChart

variable {n j : ℕ} {G G' : Type} [AddCommGroup G] [AddCommGroup G']
    {X₀ : StepOn ℝ n G G'} {B : Finset G'} {m : Finset (Mark G G')}
    {K w u Kc : ℝ} {Ag : ℕ → ℝ}

local notation "P" => RegularChart X₀ B m j K w u Kc Ag
local notation "tol" => (ChartPair.t ∘ RegularChart.toChartPair : P → ℝ)
local notation "Param" => (Fin j → ℝ)
local notation "Jet" => LiftFlatScore.JetAt

/-- Uniform bounds expressed on the fixed finite set of selected rows. -/
theorem affine_uniform (r : ℕ) (hK : 0 ≤ K) (hu : 0 < u) (hw : 0 < w)
    (hwU : w ≤ 2*u) (hw' : 8*w ≤ 1) (hKc : 1 ≤ Kc) (hj : j ≤ 8) (hr : r ≤ 8)
    (h : RowOf G ⊕ G') (hh : h ∈ ((Finset.univ ×ˢ X₀.edges B).disjSum B)) :
    UniformJets r tol (fun p z => p.X.affine (p.state z) h)
      (fun p z => p.Y.affine (p.state z) h) := by
  obtain ⟨A,L,hA,hL,hf⟩ := affine_pairs (X₀ := X₀) (B := B) (m := m) (Ag := Ag)
    r hK hu hw hwU hw' hKc hj hr
  exact ⟨A,L,hA,hL,fun p => hf p h hh⟩

open Classical in
/-- The projected mean difference is small uniformly in all regular charts with the fixed region. -/
theorem mean_uniform (r : ℕ) (hK : 0 ≤ K) (hu : 0 < u) (hw : 0 < w)
    (hwU : w ≤ 2*u) (hw' : 8*w ≤ 1) (hKc : 1 ≤ Kc) (hj : j ≤ 8) (hr : r ≤ 8)
    (y : G) :
    UniformJets r tol (fun p z => p.X.mu (p.state z) y) (fun p z => p.Y.mu (p.state z) y) := by
  obtain ⟨A,L,hA,hL,hf⟩ := affine_pairs (X₀ := X₀) (B := B) (m := m) (Ag := Ag)
    r hK hu hw hwU hw' hKc hj hr
  let C := max A K
  let L' := max 1 (max L K)
  have hC : 0 ≤ C := hA.trans (le_max_left _ _)
  have hL' : 0 ≤ L' := zero_le_one.trans (le_max_left _ _)
  let R := X₀.rows B m
  let S := X₀.free B m
  have hR (h : R) : (h : RowOf G ⊕ G') ∈ ((Finset.univ ×ˢ X₀.edges B).disjSum B) :=
    (Finset.mem_filter.mp h.property).1
  let Arot := (max 1 ((j:ℝ)*w))^r
  let M := (1+(2:ℝ)^(2*r)*Arot^2)^2 * (Fintype.card S) * (Fintype.card R) * C^3
  have hM : 0 ≤ M := by dsimp [M]; positivity
  obtain ⟨Lμ,hLμ,hMean⟩ := actual_mean_difference (E := Param) X₀ B m r Arot C hC
  refine ⟨M,Lμ*L',hM,by positivity,fun p => ?_⟩
  let V := p.toChartPair.output
  let s : StepState n G G' := ⟨B,m,p.V,p.q⟩
  have hstate (z : Param) : p.state z = varyingState s V z := rfl
  have ht : 0 ≤ L'*p.t := mul_nonneg hL' p.nonneg
  have hl₁ : L*p.t ≤ L'*p.t :=
    mul_le_mul_of_nonneg_right ((le_max_left L K).trans (le_max_right 1 _)) p.nonneg
  have hl₂ : K*p.t ≤ L'*p.t :=
    mul_le_mul_of_nonneg_right ((le_max_right L K).trans (le_max_right 1 _)) p.nonneg
  have hl₃ : p.t ≤ L'*p.t := le_mul_of_one_le_left p.nonneg (le_max_left _ _)
  have hSx : p.X.free B m = S := p.geometry.free B m
  have hSy : p.Y.free B m = S := p.toChartPair.geometry'.free B m
  have hRx : p.X.rows B m = R := p.geometry.rows B m
  have hRy : p.Y.rows B m = R := p.toChartPair.geometry'.rows B m
  have hTx (i : G) : Jet r (fun z => (p.X.parent (V z) i : Amb n)) 0 Arot :=
    p.toChartPair.rotate_jet r hw.le _
  have hTy (i : G) : Jet r (fun z => (p.Y.parent (V z) i : Amb n)) 0 Arot := by
    simpa only [← p.common.parent] using hTx i
  have hfx (h : R) : Jet r (fun z => p.X.affine (p.state z) h) 0 C :=
    (hf p h (hR h)).1.mono (le_max_left _ _)
  have hfy (h : R) : Jet r (fun z => p.Y.affine (p.state z) h) 0 C :=
    (hf p h (hR h)).2.1.mono (le_max_left _ _)
  have hd (h : R) : Jet r (fun z => p.X.affine (p.state z) h-p.Y.affine (p.state z) h)
      0 (L'*p.t) := (hf p h (hR h)).2.2.mono hl₁
  have hDC (h : RowOf G ⊕ G') (i : G) :
      ‖p.X.rowK h i‖ ≤ C ∧ ‖p.Y.rowK h i‖ ≤ C ∧ ‖p.X.rowK h i-p.Y.rowK h i‖ ≤ L'*p.t := by
    have H := p.kernels.row h i
    simpa only [Real.norm_eq_abs] using ⟨H.1.trans (le_max_right _ _),
      H.2.1.trans (le_max_right _ _),H.2.2.trans hl₃⟩
  have hCC (i i' : G) : ‖p.X.covK B m i i'‖ ≤ C ∧ ‖p.Y.covK B m i i'‖ ≤ C ∧
      ‖p.X.covK B m i i'-p.Y.covK B m i i'‖ ≤ L'*p.t :=
    ⟨(p.cov i i').1.trans (le_max_right _ _),(p.cov i i').2.1.trans (le_max_right _ _),
      (p.cov i i').2.2.trans hl₂⟩
  have hD := hMean p.X p.Y s V 0 (L'*p.t) ht p.geometry p.common rfl rfl hTx
    (fun h hh => by simpa only [hstate] using hfx ⟨h,hRx ▸ hh⟩)
    (fun h hh => by simpa only [hstate] using hd ⟨h,hRx ▸ hh⟩)
    hDC hCC y
  refine ⟨?_,?_,?_⟩
  · by_cases hy : y ∈ S
    · have H := tangentMean_jet_bound (r := r) (x := (0:Param)) (ι := S) (ρ := R)
        (T := fun z i => p.X.parent (V z) i) (F := fun z h => p.X.affine (p.state z) h)
        (D := fun h i => p.X.rowK h i) (C := fun i i' => p.X.covK B m i i')
        hC (fun i => hTx i) hfx (fun h i => (hDC h i).1)
        (fun i i' => (hCC i i').1) ⟨y,hy⟩
      convert H using 1
      funext z
      exact mu_readout p.X (p.state z) R S hRx hSx y hy
    · have hy' : y ∉ p.X.free B m := by rw [hSx]; exact hy
      simpa [StepOn.mu,state,ChartPair.state,hy'] using
        (LiftFlatScore.JetAt.const r (0:Amb n) (0:Param)).mono (by simpa using hM)
  · by_cases hy : y ∈ S
    · have H := tangentMean_jet_bound (r := r) (x := (0:Param)) (ι := S) (ρ := R)
        (T := fun z i => p.Y.parent (V z) i) (F := fun z h => p.Y.affine (p.state z) h)
        (D := fun h i => p.Y.rowK h i) (C := fun i i' => p.Y.covK B m i i')
        hC (fun i => hTy i) hfy (fun h i => (hDC h i).2.1)
        (fun i i' => (hCC i i').2.1) ⟨y,hy⟩
      convert H using 1
      funext z
      exact mu_readout p.Y (p.state z) R S hRy hSy y hy
    · have hy' : y ∉ p.Y.free B m := by rw [hSy]; exact hy
      simpa [StepOn.mu,state,ChartPair.state,hy'] using
        (LiftFlatScore.JetAt.const r (0:Amb n) (0:Param)).mono (by simpa using hM)
  · simpa only [hstate,Function.comp_apply,mul_assoc] using hD

end SigmaModel.WeightFactor.RegularChart



