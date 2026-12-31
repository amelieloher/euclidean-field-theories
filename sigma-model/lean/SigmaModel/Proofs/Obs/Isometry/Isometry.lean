module

public import SigmaModel.Proofs.Obs.Isometry.StepFactory
public import SigmaModel.Proofs.Obs.Isometry.ScalarFamily
public import SigmaModel.Proofs.Obs.Isometry.MapSymmetries
public import SigmaModel.Proofs.Obs.Isometry.MapPairSetup

/-!
# The positive decomposition (Isometry, L932–L1012; L6742–L6747,
L6816–L6821).
-/

public section
namespace SigmaModel.ObsIsometry

open ObsFold

namespace StepFactory

variable {A : ℕ → ℝ} {F : FormClass} {p : PreliminaryFamily F}
    (f : StepFactory A p)

@[expose] def Valid (g : StepGrid) (κ : Lattice → ℝ) (C : Lattice → Lattice → ℝ) : Prop :=
  g.IsRegular A ∧ f.ell₀ ≤ g.side ∧ IsForm F κ ∧
    IsForm F (g.nextForm C) ∧ g.IsCovariance κ C

@[expose] noncomputable def selected {g κ C} (h : f.Valid g κ C) :=
  f.input g κ C h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2

theorem selected_eq {g κ C} (h : f.Valid g κ C) :
    (f.selected h).g = g ∧ (f.selected h).κ = κ ∧ (f.selected h).C = C ∧
      (f.selected h).T = f.T g (p.β κ) (p.β (g.nextForm C)) :=
  f.input_eq g κ C h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2

theorem valid_swap {g κ C} (h : f.Valid g κ C) :
    f.Valid g.swapGrid (fun x => κ (swapAxes x)) (fun x y => C (swapAxes x) (swapAxes y)) := by
  refine ⟨h.1.swapGrid, h.2.1, h.2.2.1.swap, ?_, h.2.2.2.2.swap⟩
  rw [StepGrid.nextForm_swap]
  exact h.2.2.2.1.swap

theorem selected_mirror {g κ C} (h : f.Valid g κ C) :
    MirrorInput (f.selected h) (f.selected (f.valid_swap h)) := by
  obtain ⟨hg,hκ,hC,hT⟩ := f.selected_eq h
  obtain ⟨hg',hκ',hC',hT'⟩ := f.selected_eq (f.valid_swap h)
  refine ⟨by rw [hg,hg'], by rw [hκ,hκ'], by rw [hC,hC'], ?_⟩
  intro e r
  rw [hT,hT',StepGrid.nextForm_swap,p.swap _ h.2.2.1,p.swap _ h.2.2.2.1]
  exact f.mirror g κ C h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2 e r

theorem selected_map {g κ C} (h : f.Valid g κ C) :
    (f.selected h).T = f.T (f.selected h).g (f.selected h).β (f.selected h).β' := by
  obtain ⟨hg,hκ,hC,hT⟩ := f.selected_eq h
  change _ = f.T (f.selected h).g (p.β (f.selected h).κ)
    (p.β ((f.selected h).g.nextForm (f.selected h).C))
  rw [hg,hκ,hC,hT]

end StepFactory

private theorem bounded_mono {O : StepOps Lattice Lattice} {g : StepGrid} {c c' B B' : ℝ}
    (h : O.IsBounded g c B) (hc : c' ≤ c) (hB : B ≤ B') :
    O.IsBounded g c' B' := by
  have he {X Y : Type} {d : X → Y → ℝ} {K : X → Y → ℝ} {r s : ℝ}
      (hk : KernelLe d c K r s) (hd : ∀ x y, 0 ≤ d x y) :
      KernelLe d c' K r s :=
    cost_weaken hk fun x y => mul_le_mul_of_nonneg_right hc (hd x y)
  refine ⟨ObsEnergy.kernel_mono (he h.root fun _ _ => Real.sqrt_nonneg _) hB hB,
    ObsEnergy.kernel_mono (he h.root' fun _ _ => Real.sqrt_nonneg _) hB hB, ?_,
    ObsEnergy.kernel_mono (he h.isoM_coarse fun _ _ => Real.sqrt_nonneg _) hB hB,
    ObsEnergy.kernel_mono (he h.isoN fun _ _ => Real.sqrt_nonneg _) hB hB⟩
  exact ObsEnergy.kernel_mono (he h.isoM_fine fun _ _ =>
    div_nonneg (Real.sqrt_nonneg _) (Nat.cast_nonneg _))
    (div_le_div_of_nonneg_right hB (Nat.cast_nonneg _))
    (mul_le_mul_of_nonneg_right hB (Nat.cast_nonneg _))

private theorem side_large {A : ℕ → ℝ} {F : FormClass} {p : PreliminaryFamily F}
    {a B : ℝ} (d : DefectFamily A p a B) :
    ∃ ell₁ : ℕ, 0 < ell₁ ∧ ∀ g : StepGrid, ell₁ ≤ g.side →
      d.N / (g.side : ℝ)^2 ≤ 1/2 := by
  obtain ⟨ell, he⟩ := exists_nat_gt (2*d.N+1)
  have hN := d.N_pos
  have he₀ : 0 < ell := by
    by_contra! h
    have he' : ell = 0 := by omega
    rw [he', Nat.cast_zero] at he
    linarith
  refine ⟨ell,he₀,?_⟩
  intro g hg
  have hg' : (ell : ℝ) ≤ g.side := by exact_mod_cast hg
  have hs : (1:ℝ) ≤ g.side := by exact_mod_cast he₀.trans_le hg
  have hs' : 0 < (g.side:ℝ)^2 := by positivity
  apply (div_le_iff₀ hs').mpr
  nlinarith only [he,hg',hs,sq_nonneg ((g.side:ℝ)-1)]

end SigmaModel.ObsIsometry

namespace SigmaModel.ObsIsometry

open ObsFold

private theorem selected_comparison {A : ℕ → ℝ} {F : FormClass}
    {p : PreliminaryFamily F} (f : StepFactory A p) (d : DefectFamily A p f.a f.B)
    {lam : ℝ} (hl : 2*d.M+2 ≤ lam) {q : CorrectedFamily p lam}
    (R : RootFamily q) (S : ScalarFamily d lam) {r M : ℝ}
    (hr : 0 < r) (hM : 0 < M) (hra : r ≤ f.a) (hrp : r ≤ p.c)
    (hrR : r ≤ R.c) (hrS : r ≤ S.rate)
    (hbudget : ∀ s, d.N / (s.g.side : ℝ)^2 ≤ 1/2 → MapBudgetData d R false s r M)
    (ell₀ : ℕ) (hell₀ : f.ell₀ ≤ ell₀) (hell₁ : 0 < ell₀)
    (hlarge : ∀ g : StepGrid, ell₀ ≤ g.side → d.N / (g.side : ℝ)^2 ≤ 1/2) :
    ∀ ell : ℕ, ell₀ ≤ ell → ∃ Bℓ : ℝ, 0 < Bℓ ∧
      ∀ (s s' : StepInput A p f.a f.B) (t : ℝ),
        s.g = s'.g → s.g.side = ell → 0 ≤ t →
        s.T = f.T s.g s.β s.β' → s'.T = f.T s'.g s'.β s'.β' →
        FormDistLe s.κ s'.κ F.rate t → FormDistLe s.κ' s'.κ' F.rate t →
        KernelLe (fun (ρ : RowOf Lattice ⊕ Lattice) (r : RowOf Lattice) =>
            Sum.elim (fun ρ => s.g.centreDist (rowSite ρ) (rowSite r))
              (fun Y => euclNorm (Y - rowSite r)) ρ) Bℓ⁻¹
          ((completedOps d R false s).isoM - (completedOps d R false s').isoM)
          (Bℓ*t) (Bℓ*t) ∧
        KernelLe (fun (h : RowOf Lattice ⊕ Lattice) (r : RowOf Lattice) =>
          euclNorm (Sum.elim rowSite id h - rowSite r)) Bℓ⁻¹
          ((completedOps d R false s).isoN - (completedOps d R false s').isoN)
          (Bℓ*t) (Bℓ*t) := by
  intro ell he
  have he₀ : 0 < ell := hell₁.trans_le he
  obtain ⟨L,hL,hT⟩ := f.diff ell (hell₀.trans he)
  obtain ⟨b,K,hb,hK,hS⟩ := scalar_family_comparison d f.a_pos f.B_pos hl hL ell he₀
  have hlam : 0 ≤ lam := by linarith [d.M_pos]
  obtain ⟨r',M',hr',hM',hpair⟩ := map_pair_budget d R hlam hr hM hrp hrR hra hrS
    hb hK hL S.bound_pos ell he₀
  let Bℓ := max (ell/r') (1+4*M'^4+3*M'^3+2*M'^2)
  have heR : 0 < (ell:ℝ) := by exact_mod_cast he₀
  have hBℓ : 0 < Bℓ := (div_pos heR hr').trans_le (le_max_left _ _)
  have hi : Bℓ⁻¹ ≤ r'/ell := by
    rw [← inv_div]
    exact (inv_le_inv₀ hBℓ (div_pos heR hr')).2 (le_max_left _ _)
  have h₁ : 4*M'^4+2*M'^2 ≤ Bℓ := by
    have hh : 0 ≤ 3*M'^3 := by positivity
    exact (show 4*M'^4+2*M'^2 ≤ 1+4*M'^4+3*M'^3+2*M'^2 by linarith).trans
      (le_max_right _ _)
  have h₂ : 3*M'^3+2*M'^2 ≤ Bℓ := by
    have hh : 0 ≤ 4*M'^4 := by positivity
    exact (show 3*M'^3+2*M'^2 ≤ 1+4*M'^4+3*M'^3+2*M'^2 by linarith).trans
      (le_max_right _ _)
  refine ⟨Bℓ,hBℓ,?_⟩
  intro s s' t hg hs ht hts hts' hκ hκ'
  have hlarge₁ : d.N / (s.g.side : ℝ)^2 ≤ 1/2 := hlarge s.g (hs ▸ he)
  have hs' : s'.g.side = ell := hg ▸ hs
  have hlarge₂ : d.N / (s'.g.side : ℝ)^2 ≤ 1/2 := hlarge s'.g (hs' ▸ he)
  have hTd := hT s s' t hg hs ht hts hts' hκ hκ'
  have hSd := hS s s' t hg hs ht hlarge₁ hlarge₂ hκ hκ' hTd
  have hp := hpair s s' t hg hs ht (hbudget s hlarge₁) (hbudget s' hlarge₂)
    hκ hκ' hTd (S.data false s hlarge₁).1 (S.data false s' hlarge₂).1 hSd
  obtain ⟨hm,hn⟩ := completedOps_comparison hr' hM'.le hp
  have hrℓ : Bℓ⁻¹ ≤ r'/s.g.side := by rw [hs]; exact hi
  have hrN : Bℓ⁻¹ ≤ r' := hi.trans (div_le_self hr'.le (by exact_mod_cast he₀))
  refine ⟨ObsEnergy.kernel_mono (cost_weaken hm fun i j => ?_)
      (mul_le_mul_of_nonneg_right h₁ ht) (mul_le_mul_of_nonneg_right h₁ ht),
    ObsEnergy.kernel_mono (cost_weaken hn fun _ _ =>
      mul_le_mul_of_nonneg_right hrN (Real.sqrt_nonneg _))
      (mul_le_mul_of_nonneg_right h₂ ht) (mul_le_mul_of_nonneg_right h₂ ht)⟩
  apply mul_le_mul_of_nonneg_right hrℓ
  cases i <;> exact Real.sqrt_nonneg _

end SigmaModel.ObsIsometry

namespace SigmaModel

open ObsIsometry ObsFold

theorem Isometry.proof : Isometry.Stmt := by
  classical
  intro A F
  obtain ⟨p⟩ := exists_preliminary_family F
  obtain ⟨f⟩ := exists_step_factory A p
  obtain ⟨d⟩ := exists_defect_family A p f.a_pos f.B_pos
  let lam := 2*d.M+2
  have hl : 0 ≤ lam := by dsimp [lam]; linarith [d.M_pos]
  obtain ⟨q⟩ := exists_corrected_family p lam hl
  obtain ⟨R⟩ := exists_root_family q
  obtain ⟨S⟩ := exists_scalar_family d f.a_pos.le (lam := lam) le_rfl
  obtain ⟨ell₁,h₁,hlarge⟩ := side_large d
  let ell₀ := max f.ell₀ ell₁
  have hell₀ : f.ell₀ ≤ ell₀ := le_max_left _ _
  have hell₁ : 0 < ell₀ := h₁.trans_le (le_max_right _ _)
  have hbig (g : StepGrid) (h : ell₀ ≤ g.side) : d.N / (g.side:ℝ)^2 ≤ 1/2 :=
    hlarge g ((le_max_right f.ell₀ ell₁).trans h)
  obtain ⟨r,M,hr,hM,hra,hrp,hrq,hrR,hrS,hbudget⟩ :=
    uniform_map_budget d R f.a_pos f.B_pos hl S.rate_pos S.bound_pos
  let c := min r R.c
  let B := max R.B (1+M+2*M^2+M^3+M^4)
  have hc : 0 < c := lt_min hr R.c_pos
  have hB : 0 < B := R.B_pos.trans_le (le_max_left _ _)
  let step (first : Bool) (g : StepGrid) (κ : Lattice → ℝ)
      (C : Lattice → Lattice → ℝ) : StepOps Lattice Lattice :=
    if h : f.Valid g κ C then completedOps d R first (f.selected h)
    else { cov := 0, pred := 0, avg := 0, root := 0, root' := 0, isoM := 0, isoN := 0 }
  have hstep first g κ C (h : f.Valid g κ C) :
      step first g κ C = completedOps d R first (f.selected h) := by simp [step,h]
  have hroot {κ ε} (h : EdgeCoef.IsRoot ε κ R.c₀ R.c R.B) :
      EdgeCoef.IsRoot ε κ R.c₀ c B :=
    { h with bound := dist_mono h.bound (min_le_right _ _) (le_max_left _ _) }
  refine ⟨R.c₀,c,B,ell₀,R.root,step,R.c₀_pos,R.c₀_lt,hc,hB,
    fun κ hk => ⟨hroot (R.data κ hk),R.swap κ hk⟩,hroot R.first,?_,?_,?_⟩
  · intro g first κ C hg he hk hk' hcov hf
    have hv : f.Valid g κ C := ⟨hg,hell₀.trans he,hk,hk',hcov⟩
    let s := f.selected hv
    obtain ⟨hsg,hsk,hsc,hst⟩ := f.selected_eq hv
    have hsf : first = true → s.κ = laplaceForm := fun h => hsk.trans (hf h)
    have hsl : d.N / (s.g.side:ℝ)^2 ≤ 1/2 := by rw [hsg]; exact hbig g he
    obtain ⟨hS,hSe,hSq⟩ := S.data first s hsl
    have hbud := hbudget first s hsf hS
    have hexc := exact_completedOps d R first s f.a_pos.le hsf S.rate_pos hS hSe hSq
    have hbnd : (completedOps d R first s).IsBounded s.g c B :=
      bounded_mono (completed_bounded hbud) (min_le_left _ _) (le_max_right _ _)
    have hcv := completed_covariant d R first s hsf (S.turn first s hsl)
    let s' := f.selected (f.valid_swap hv)
    have hm : MirrorInput s s' := f.selected_mirror hv
    have hsl' : d.N / (s'.g.side:ℝ)^2 ≤ 1/2 := by rw [hm.grid]; exact hsl
    have hsw := completed_swap d R first s hm (S.swap first s s' hm hsl hsl')
    rw [hstep first g κ C hv, hstep first _ _ _ (f.valid_swap hv)]
    have hstp : (completedOps d R first s).IsStep s.g s.C (inputRoot R first s)
        (R.root s.κ') := ⟨rfl,rfl,rfl,rfl,rfl⟩
    change (completedOps d R first s).IsStep g C _ _ ∧ _
    have hroot' : inputRoot R first s = (if first then edgeScalar √(1-R.c₀) else R.root κ) := by
      rw [inputRoot,hsk]
    have hnext : s.κ' = g.nextForm C := by change s.g.nextForm s.C = _; rw [hsg,hsc]
    rw [hsg,hsc,hroot',hnext] at hstp
    rw [show s.g = g from hsg] at hbnd hcv
    exact ⟨hstp,hexc,hbnd,hcv,hsw⟩
  · intro κ κ' t hk hk' hd
    have ht : 0 ≤ t := by simpa using hd ∅
    exact dist_mono (R.diff _ _ t hk hk' hd) (min_le_right _ _)
      (mul_le_mul_of_nonneg_right (le_max_left _ _) ht)
  · have hcmp := selected_comparison f d (lam := lam) le_rfl R S hr hM hra hrp hrR hrS
      (fun s hs => hbudget false s (by simp) (S.data false s hs).1) ell₀ hell₀ hell₁ hbig
    intro ell he
    obtain ⟨Bℓ,hBℓ,hcmp⟩ := hcmp ell he
    refine ⟨Bℓ,hBℓ,?_⟩
    intro g hg hs κ κ' C C' t hk hk' hn hn' hv hv' hd hd'
    have he' : ell₀ ≤ g.side := hs ▸ he
    have hv₁ : f.Valid g κ C := ⟨hg,hell₀.trans he',hk,hn,hv⟩
    have hv₂ : f.Valid g κ' C' := ⟨hg,hell₀.trans he',hk',hn',hv'⟩
    let s := f.selected hv₁
    let s' := f.selected hv₂
    obtain ⟨hg₁,hk₁,hC₁,hT₁⟩ := f.selected_eq hv₁
    obtain ⟨hg₂,hk₂,hC₂,hT₂⟩ := f.selected_eq hv₂
    have ht : 0 ≤ t := by simpa using hd ∅
    have hd₁ : FormDistLe s.κ s'.κ F.rate t := by rw [hk₁,hk₂]; exact hd
    have hd₂ : FormDistLe s.κ' s'.κ' F.rate t := by
      change FormDistLe (s.g.nextForm s.C) (s'.g.nextForm s'.C) F.rate t
      rw [hg₁,hC₁,hg₂,hC₂]
      exact hd'
    have hh := hcmp s s' t (hg₁.trans hg₂.symm) ((congrArg StepGrid.side hg₁).trans hs) ht
      (f.selected_map hv₁) (f.selected_map hv₂) hd₁ hd₂
    rw [hstep false g κ C hv₁,hstep false g κ' C' hv₂]
    rw [show s.g = g from hg₁] at hh
    exact hh

end SigmaModel
