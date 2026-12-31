module

public import SigmaModel.Proofs.Obs.Isometry.CompletedMaps
public import SigmaModel.Proofs.Obs.Isometry.KernelComparison

/-!
# Weighted row and column budgets for the completed maps (Isometry, L946,
L1002–L1006).
-/

public section

namespace SigmaModel.ObsIsometry

open ObsFold
local infixr:75 " ⬝ " => kerMul
local postfix:max "ᵀ" => kerT

theorem identity_bound {X : Type} (x : X → ℂ) (r : ℝ) :
    KernelLe (fun i j => ‖x i - x j‖) r (kerOne : X → X → ℝ) 1 1 := by
  classical
  have he (i j : X) :
      Real.exp (r * ‖x i - x j‖) * ‖kerOne i j‖ = if i = j then 1 else 0 := by
    by_cases h : i = j
    · subst j; simp [kerOne]
    · simp [kerOne, h]
  constructor
  · intro i
    simp_rw [he]
    refine ⟨summable_of_ne_finset_zero (s := {i}) (fun j hj => ?_), ?_⟩
    · have hn : j ≠ i := by simpa using hj
      simp [Ne.symm hn]
    · rw [tsum_eq_single i]
      · simp
      · intro j hj; simp [Ne.symm hj]
  · intro j
    simp_rw [he]
    refine ⟨summable_of_ne_finset_zero (s := {j}) (fun i hi => ?_), ?_⟩
    · have hn : i ≠ j := by simpa using hi
      simp [hn]
    · rw [tsum_eq_single j]
      · simp
      · intro i hi; simp [hi]

theorem kernel_position_transpose {X Y : Type} {x : X → ℂ} {y : Y → ℂ}
    {K : X → Y → ℝ} {r a b : ℝ} (h : KernelLe (fun i j => ‖x i - y j‖) r K a b) :
    KernelLe (fun i j => ‖y i - x j‖) r Kᵀ b a := by
  have he (i : X) (j : Y) : ‖y j - x i‖ = ‖x i - y j‖ := norm_sub_rev _ _
  exact ⟨fun j => by simpa only [kerT, he] using h.2 j,
    fun i => by simpa only [kerT, he] using h.1 i⟩

theorem sum_position_rows {X Y Z : Type} (x : X → ℂ) (y : Y → ℂ) (z : Z → ℂ)
    {a r c s t : ℝ} {K : X → Z → ℝ} {J : Y → Z → ℝ}
    (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hK : KernelLe (fun i j => ‖x i - z j‖) a K r c)
    (hJ : KernelLe (fun i j => ‖y i - z j‖) a J s t) :
    KernelLe (fun i j => ‖Sum.elim x y i - z j‖) a (Sum.elim K J) (r+s) (c+t) := by
  constructor
  · intro i
    cases i with
    | inl i => exact ⟨(hK.1 i).1, (hK.1 i).2.trans (le_add_of_nonneg_right hs)⟩
    | inr i => exact ⟨(hJ.1 i).1, (hJ.1 i).2.trans (le_add_of_nonneg_left hr)⟩
  · intro j
    let f (i : X ⊕ Y) := Real.exp (a * ‖Sum.elim x y i - z j‖) * ‖Sum.elim K J i j‖
    have h₁ : Summable (f ∘ Sum.inl) := (hK.2 j).1
    have h₂ : Summable (f ∘ Sum.inr) := (hJ.2 j).1
    exact ⟨h₁.sum f h₂, (h₁.tsum_sum h₂).le.trans (add_le_add (hK.2 j).2 (hJ.2 j).2)⟩

/-- A common budget for the elementary factors of a completed map. -/
structure MapBudgetData {A : ℕ → ℝ} {F : FormClass} {p : PreliminaryFamily F}
    {a B lam : ℝ} (d : DefectFamily A p a B) {q : CorrectedFamily p lam}
    (R : RootFamily q) (first : Bool) (s : StepInput A p a B) (r M : ℝ) : Prop where
  rate : 0 < r
  bound : 0 < M
  E : KernelLe (fun e f : EdgeOf Lattice => euclNorm (e.1 - f.1)) r
    (edgeKer (inputRoot R first s)) M M
  E' : KernelLe (fun e f : EdgeOf Lattice => euclNorm (e.1 - f.1)) r
    (edgeKer (R.root s.κ')) M M
  A : KernelLe (fun ρ e => ‖finePlace s.g (rowSite ρ) - finePlace s.g e.1‖) r
    (fineTall R first s) M M
  A' : KernelLe (fun ρ e => ‖coarsePlace s.g (rowSite ρ) - coarsePlace s.g e.1‖) r
    (coarseTall R s) M M
  I : KernelLe (fun e f => ‖finePlace s.g e.1 - finePlace s.g f.1‖) r
    (fineInv (lam := lam) first s) M M
  I' : KernelLe (fun e f => ‖coarsePlace s.g e.1 - coarsePlace s.g f.1‖) r
    (coarseInv (lam := lam) s) M M
  T : KernelLe (fun e f => ‖finePlace s.g e.1 - coarsePlace s.g f.1‖) r
    s.T (M / s.g.side) (M * s.g.side)
  D : KernelLe (fun e Y => ‖coarsePlace s.g e.1 - coarsePlace s.g Y‖) r
    (gradKer unitStep) M M
  Fker : KernelLe (fun Y e => ‖coarsePlace s.g Y - coarsePlace s.g e.1‖) r
    (plaquetteFactor (lam := lam) d first s) M M

theorem completed_bounded {A : ℕ → ℝ} {F : FormClass} {p : PreliminaryFamily F}
    {a B lam : ℝ} {d : DefectFamily A p a B} {q : CorrectedFamily p lam}
    {R : RootFamily q} {first : Bool} {s : StepInput A p a B} {r M : ℝ}
    (h : MapBudgetData d R first s r M) :
    (completedOps d R first s).IsBounded s.g r (1 + M + 2 * M^2 + M^3 + M^4) := by
  let x (e : EdgeOf Lattice) := finePlace s.g e.1
  let y (e : EdgeOf Lattice) := coarsePlace s.g e.1
  let X (ρ : RowOf Lattice) := finePlace s.g (rowSite ρ)
  let Y (ρ : RowOf Lattice) := coarsePlace s.g (rowSite ρ)
  let Z := coarsePlace s.g
  have hM := h.bound
  have hr := h.rate.le
  have hL : 0 < (s.g.side : ℝ) := by exact_mod_cast s.grid.lawful.side_pos
  let C := 1 + M + 2 * M^2 + M^3 + M^4
  have h₂ : 0 ≤ M^2 := by positivity
  have h₃ : 0 ≤ M^3 := by positivity
  have h₄ : 0 ≤ M^4 := by positivity
  have hCM : M ≤ C := by dsimp [C]; linarith
  have hC₂ : M^2 ≤ C := by dsimp [C]; linarith
  have hC₄ : M^4 ≤ C := by dsimp [C]; linarith
  have hC₃ : 1 + M^3 + M^2 ≤ C := by dsimp [C]; linarith
  refine ⟨ObsEnergy.kernel_mono h.E hCM hCM,
    ObsEnergy.kernel_mono h.E' hCM hCM,
    ?_, ?_, ?_⟩
  · have h₁ := position_mul x y Y hr (by positivity : 0 ≤ M / (s.g.side : ℝ))
      (by positivity : 0 ≤ M * (s.g.side : ℝ)) hM.le hM.le h.T
      (kernel_position_transpose h.A')
    have h₂ := position_mul x x Y hr hM.le hM.le
      (by positivity : 0 ≤ M / (s.g.side : ℝ) * M)
      (by positivity : 0 ≤ M * (s.g.side : ℝ) * M) h.I h₁
    have h₃ := position_mul X x Y hr hM.le hM.le
      (by positivity : 0 ≤ M * (M / (s.g.side : ℝ) * M))
      (by positivity : 0 ≤ M * (M * (s.g.side : ℝ) * M)) h.A h₂
    have hf : KernelLe (fun ρ f => s.g.centreDist (rowSite ρ) (rowSite f) / s.g.side) r
        (fun ρ f => (completedOps d R first s).isoM (Sum.inl ρ) f)
        (M^4 / s.g.side) (M^4 * s.g.side) := by
      have he : (fun ρ f => ‖X ρ - Y f‖) =
          (fun ρ f => s.g.centreDist (rowSite ρ) (rowSite f) / s.g.side) :=
        funext fun ρ => funext fun f => mixedPlace_dist s.grid.lawful _ _
      rw [he] at h₃
      change KernelLe _ _ (fun ρ f => (completedOps d R first s).isoM (Sum.inl ρ) f) _ _ at h₃
      convert h₃ using 1 <;> ring
    exact ObsEnergy.kernel_mono hf (div_le_div_of_nonneg_right hC₄ hL.le)
      (mul_le_mul_of_nonneg_right hC₄ hL.le)
  · have h₁ := position_mul Y y Z hr hM.le hM.le hM.le hM.le h.A' h.D
    have h₂ := kernel_position_transpose h₁
    have hh : KernelLe (fun (i : Lattice) (j : RowOf Lattice) =>
        euclNorm (i - rowSite j)) r
        (fun i j => (completedOps d R first s).isoM (Sum.inr i) j) (M^2) (M^2) := by
      have he : (fun i f => ‖Z i - Y f‖) = (fun i f => euclNorm (i-rowSite f)) :=
        funext fun i => funext fun f => coarsePlace_dist s.grid.lawful _ _
      rw [he] at h₂
      simpa only [completedOps, Sum.elim_inr, pow_two] using h₂
    exact ObsEnergy.kernel_mono hh hC₂ hC₂
  · have h₁ := position_mul y y Y hr hM.le hM.le hM.le hM.le h.I'
      (kernel_position_transpose h.A')
    have h₂ := position_mul Y y Y hr hM.le hM.le
      (by positivity : 0 ≤ M * M) (by positivity : 0 ≤ M * M) h.A' h₁
    have h₃ := kernel_sub_bound (identity_bound Y r) h₂
    have h₄ := position_mul Z y Y hr hM.le hM.le hM.le hM.le h.Fker
      (kernel_position_transpose h.A')
    have h₅ := sum_position_rows Y Z Y (by positivity) (by positivity) h₃ h₄
    have he : KernelLe (fun (h : RowOf Lattice ⊕ Lattice) (f : RowOf Lattice) =>
        ‖Sum.elim Y Z h - Y f‖) r (completedOps d R first s).isoN
        (1 + M^3 + M^2) (1 + M^3 + M^2) := by
      simpa only [completedOps, pow_succ, pow_zero, one_mul, mul_assoc, mul_one] using h₅
    have he' : KernelLe (fun (h : RowOf Lattice ⊕ Lattice) (f : RowOf Lattice) =>
        euclNorm (Sum.elim rowSite id h - rowSite f)) r (completedOps d R first s).isoN
        (1 + M^3 + M^2) (1 + M^3 + M^2) := by
      have hdist (h : RowOf Lattice ⊕ Lattice) (f : RowOf Lattice) :
          ‖Sum.elim Y Z h - Y f‖ = euclNorm (Sum.elim rowSite id h - rowSite f) := by
        cases h <;> exact coarsePlace_dist s.grid.lawful _ _
      simpa only [hdist] using he
    exact ObsEnergy.kernel_mono he' hC₃ hC₃

end SigmaModel.ObsIsometry
