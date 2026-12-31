module

public import SigmaModel.Proofs.Obs.Isometry.MapBudgets
public import SigmaModel.Proofs.Obs.Isometry.DefectComparison

/-!
# Fixed-side comparisons for the products in L1005 (Isometry,
L6816–L6821).
-/

public section
namespace SigmaModel.ObsIsometry

open ObsFold
local infixr:75 " ⬝ " => kerMul
local postfix:max "ᵀ" => kerT

structure MapPairBudget {A : ℕ → ℝ} {F : FormClass} {p : PreliminaryFamily F}
    {a B lam : ℝ} (d : DefectFamily A p a B) {q : CorrectedFamily p lam}
    (R : RootFamily q) (s s' : StepInput A p a B) (r t M : ℝ) : Prop where
  A : KernelPair (fun ρ => finePlace s.g (rowSite ρ)) (fun e => finePlace s.g e.1)
    r t (fineTall R false s) (fineTall R false s') M M M M
  A' : KernelPair (fun ρ => coarsePlace s.g (rowSite ρ)) (fun e => coarsePlace s.g e.1)
    r t (coarseTall R s) (coarseTall R s') M M M M
  I : KernelPair (fun e => finePlace s.g e.1) (fun e => finePlace s.g e.1)
    r t (fineInv (lam := lam) false s) (fineInv (lam := lam) false s') M M M M
  I' : KernelPair (fun e => coarsePlace s.g e.1) (fun e => coarsePlace s.g e.1)
    r t (coarseInv (lam := lam) s) (coarseInv (lam := lam) s') M M M M
  T : KernelPair (fun e => finePlace s.g e.1) (fun e => coarsePlace s.g e.1)
    r t s.T s'.T M M M M
  D : KernelPair (fun e => coarsePlace s.g e.1) (coarsePlace s.g)
    r t (gradKer unitStep) (gradKer unitStep) M M M M
  Fker : KernelPair (coarsePlace s.g) (fun e => coarsePlace s.g e.1)
    r t (plaquetteFactor (lam := lam) d false s) (plaquetteFactor (lam := lam) d false s') M M M M

theorem completedOps_comparison {A : ℕ → ℝ} {F : FormClass} {p : PreliminaryFamily F}
    {a B lam : ℝ} {d : DefectFamily A p a B} {q : CorrectedFamily p lam}
    {R : RootFamily q} {s s' : StepInput A p a B} {r t M : ℝ}
    (hr : 0 < r) (hM : 0 ≤ M) (h : MapPairBudget d R s s' r t M) :
    let O := completedOps d R false s
    let O' := completedOps d R false s'
    KernelLe (fun (ρ : RowOf Lattice ⊕ Lattice) (f : RowOf Lattice) =>
      Sum.elim (fun ρ => s.g.centreDist (rowSite ρ) (rowSite f))
        (fun Y => euclNorm (Y - rowSite f)) ρ)
      (r / s.g.side) (O.isoM - O'.isoM) ((4*M^4+2*M^2)*t) ((4*M^4+2*M^2)*t) ∧
    KernelLe (fun (h : RowOf Lattice ⊕ Lattice) (f : RowOf Lattice) =>
      euclNorm (Sum.elim rowSite id h - rowSite f)) r (O.isoN - O'.isoN)
      ((3*M^3+2*M^2)*t) ((3*M^3+2*M^2)*t) := by
  let X (ρ : RowOf Lattice) := finePlace s.g (rowSite ρ)
  let Y (ρ : RowOf Lattice) := coarsePlace s.g (rowSite ρ)
  let Z := coarsePlace s.g
  have hL : (1 : ℝ) ≤ s.g.side := by exact_mod_cast s.grid.lawful.side_pos
  have ht := h.T.diff_nonneg
  have hm := (h.A.mul (h.I.mul (h.T.mul h.A'.transpose))).difference
  have hc := (h.A'.mul h.D).transpose.difference
  have hs := (h.A'.mul (h.I'.mul h.A'.transpose)).neg.difference
  have hp := (h.Fker.mul h.A'.transpose).difference
  let O := completedOps d R false s
  let O' := completedOps d R false s'
  have hmf : KernelLe (fun ρ f => ‖X ρ - Y f‖) r
      (fun ρ f => O.isoM (Sum.inl ρ) f - O'.isoM (Sum.inl ρ) f)
      (4*M^4*t) (4*M^4*t) := by
    change KernelLe _ _ (fun ρ f => O.isoM (Sum.inl ρ) f - O'.isoM (Sum.inl ρ) f) _ _ at hm
    convert hm using 1 <;> ring
  have hmc : KernelLe (fun i f => ‖Z i - Y f‖) r
      (fun i f => O.isoM (Sum.inr i) f - O'.isoM (Sum.inr i) f)
      (2*M^2*t) (2*M^2*t) := by
    change KernelLe _ _ (fun i f => O.isoM (Sum.inr i) f - O'.isoM (Sum.inr i) f) _ _ at hc
    convert hc using 1 <;> ring
  have hne : KernelLe (fun ρ f => ‖Y ρ - Y f‖) r
      (fun ρ f => O.isoN (Sum.inl ρ) f - O'.isoN (Sum.inl ρ) f)
      (3*M^3*t) (3*M^3*t) := by
    have he : (fun ρ f => O.isoN (Sum.inl ρ) f - O'.isoN (Sum.inl ρ) f) =
      -(coarseTall R s ⬝ (coarseInv (lam := lam) s ⬝ (coarseTall R s)ᵀ)) -
        -(coarseTall R s' ⬝ (coarseInv (lam := lam) s' ⬝ (coarseTall R s')ᵀ)) := by
      funext x y
      simp only [O, O', completedOps, Sum.elim_inl, Pi.sub_apply, Pi.neg_apply]
      ring
    rw [he]
    convert hs using 1 <;> ring
  have hnp : KernelLe (fun i f => ‖Z i - Y f‖) r
      (fun i f => O.isoN (Sum.inr i) f - O'.isoN (Sum.inr i) f)
      (2*M^2*t) (2*M^2*t) := by
    change KernelLe _ _ (fun i f => O.isoN (Sum.inr i) f - O'.isoN (Sum.inr i) f) _ _ at hp
    convert hp using 1 <;> ring
  have hMsum := sum_position_rows X Z Y (by positivity) (by positivity) hmf hmc
  have hNsum := sum_position_rows Y Z Y (by positivity) (by positivity) hne hnp
  have he₁ : Sum.elim (fun ρ f => O.isoM (Sum.inl ρ) f - O'.isoM (Sum.inl ρ) f)
      (fun i f => O.isoM (Sum.inr i) f - O'.isoM (Sum.inr i) f) = O.isoM - O'.isoM := by
    funext i f; cases i <;> rfl
  have he₂ : Sum.elim (fun ρ f => O.isoN (Sum.inl ρ) f - O'.isoN (Sum.inl ρ) f)
      (fun i f => O.isoN (Sum.inr i) f - O'.isoN (Sum.inr i) f) = O.isoN - O'.isoN := by
    funext i f; cases i <;> rfl
  rw [he₁, ← add_mul] at hMsum
  rw [he₂, ← add_mul] at hNsum
  refine ⟨?_, ?_⟩
  · apply cost_weaken hMsum
    intro i f
    cases i with
    | inl ρ =>
      change r / (s.g.side : ℝ) * s.g.centreDist (rowSite ρ) (rowSite f) ≤
        r * ‖X ρ - Y f‖
      change _ ≤ r * ‖finePlace s.g (rowSite ρ) - coarsePlace s.g (rowSite f)‖
      rw [mixedPlace_dist s.grid.lawful]
      ring_nf
      rfl
    | inr i =>
      change r / (s.g.side : ℝ) * euclNorm (i - rowSite f) ≤ r * ‖Z i - Y f‖
      change _ ≤ r * ‖coarsePlace s.g i - coarsePlace s.g (rowSite f)‖
      rw [coarsePlace_dist s.grid.lawful]
      exact mul_le_mul_of_nonneg_right (div_le_self hr.le hL) (Real.sqrt_nonneg _)
  · apply cost_weaken hNsum
    intro i f
    cases i with
    | inl ρ =>
      change r * euclNorm (rowSite ρ - rowSite f) ≤ r * ‖Y ρ - Y f‖
      change r * euclNorm (rowSite ρ - rowSite f) ≤
        r * ‖coarsePlace s.g (rowSite ρ) - coarsePlace s.g (rowSite f)‖
      rw [coarsePlace_dist s.grid.lawful]
    | inr i =>
      change r * euclNorm (i - rowSite f) ≤ r * ‖Z i - Y f‖
      change _ ≤ r * ‖coarsePlace s.g i - coarsePlace s.g (rowSite f)‖
      rw [coarsePlace_dist s.grid.lawful]

end SigmaModel.ObsIsometry
