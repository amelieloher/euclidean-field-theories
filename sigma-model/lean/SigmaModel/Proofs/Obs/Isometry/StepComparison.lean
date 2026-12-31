module

public import SigmaModel.Proofs.Obs.Isometry.StepBounds
public import SigmaModel.Proofs.Obs.Isometry.KernelComparison

/-!
# Fixed-side comparison of preliminary transverse kernels
(Isometry, L6816–L6821).
-/

public section

namespace SigmaModel.ObsIsometry

open ObsFold
local infixr:75 " ⬝ " => kerMul

variable {A : ℕ → ℝ} {F : FormClass} {p : PreliminaryFamily F} {a B : ℝ}

/-- Bounds for the elementary kernels of two steps on the same grid. -/
structure StepPairBudget (d d' : StepInput A p a B) (r t M : ℝ) : Prop where
  T : KernelPair (fun e => finePlace d.g e.1) (fun f => coarsePlace d.g f.1)
    r t d.T d'.T M M M M
  I : KernelPair (fun e => finePlace d.g e.1) (fun f => finePlace d.g f.1)
    r t (edgeKer d.J) (edgeKer d'.J) M M M M
  I' : KernelPair (fun e => coarsePlace d.g e.1) (fun f => coarsePlace d.g f.1)
    r t (edgeKer d.J') (edgeKer d'.J') M M M M
  B' : KernelPair (fun e => coarsePlace d.g e.1) (fun f => coarsePlace d.g f.1)
    r t (edgeKer d.β') (edgeKer d'.β') M M M M
  D : KernelPair (fun e => coarsePlace d.g e.1) (coarsePlace d.g) r t
    (gradKer unitStep) (gradKer unitStep) M M M M
  curl : KernelPair (finePlace d.g) (fun e => finePlace d.g e.1) r t
    curlKer curlKer M M M M

theorem defect_comparison {d d' : StepInput A p a B} {r t M : ℝ}
    (h : StepPairBudget d d' r t M) :
    KernelLe (fun e f : EdgeOf Lattice => euclNorm (e.1 - f.1)) r
      (d.H - d'.H) ((3*M^3 + 4*M^4 + 5*M^5) * t) ((3*M^3 + 4*M^4 + 5*M^5) * t) ∧
    KernelLe (fun x f => d.g.centreDist x f.1 / d.g.side) r
      (d.W - d'.W) ((4*M^4) * t) ((4*M^4) * t) := by
  have hU := (h.I'.add (h.T.transpose.mul (h.I.mul h.T)).neg).add
    (h.D.mul h.D.transpose).neg
  have hH := (h.B'.mul (hU.mul h.B')).difference
  have hW := (h.curl.mul (h.I.mul (h.T.mul h.B'))).difference
  simp only [← sub_eq_add_neg] at hH
  change KernelLe _ _ (d.H - d'.H) _ _ at hH
  have he : (fun e f : EdgeOf Lattice => ‖coarsePlace d.g e.1 - coarsePlace d.g f.1‖) =
      (fun e f => euclNorm (e.1 - f.1)) :=
    funext fun e => funext fun f => coarsePlace_dist d.grid.lawful e.1 f.1
  rw [he] at hH
  change KernelLe _ _ (d.W - d'.W) _ _ at hW
  have he' : (fun x (f : EdgeOf Lattice) => ‖finePlace d.g x - coarsePlace d.g f.1‖) =
      (fun x f => d.g.centreDist x f.1 / d.g.side) :=
    funext fun x => funext fun f => mixedPlace_dist d.grid.lawful x f.1
  rw [he'] at hW
  constructor
  · convert hH using 1 <;> ring
  · convert hW using 1 <;> ring

/-- Two preliminary steps on a fixed side: all comparison constants depend
only on the input budgets and the side, not on the forms or the grid. -/
theorem step_pair_budget (p : PreliminaryFamily F) {a B r L : ℝ}
    (hr : 0 < r) (hra : r ≤ a) (hrc : r ≤ p.c) (hB : 0 < B) (hL : 0 ≤ L)
    (ell : ℕ) (hell : 0 < ell) :
    ∃ M : ℝ, 0 < M ∧ ∀ (d d' : StepInput A p a B) (t : ℝ),
      d.g = d'.g → d.g.side = ell → 0 ≤ t →
      FormDistLe d.κ d'.κ F.rate t → FormDistLe d.κ' d'.κ' F.rate t →
      KernelLe (fun e f : EdgeOf Lattice => d.g.centreDist e.1 f.1 / d.g.side)
        a (d.T - d'.T) (L * t) (L * t) → StepPairBudget d d' r t M := by
  have hpB := p.B_pos
  have he : (1 : ℝ) ≤ ell := by exact_mod_cast hell
  let M := 1 + 2 * B * ell + L + p.B + 2 * p.B ^ 3 + 4 * Real.exp r
  have hM : 0 < M := by dsimp [M]; positivity
  have h₁ : 0 ≤ 2 * B * ell := by positivity
  have h₂ : 0 ≤ 2 * p.B ^ 3 := by positivity
  have h₃ := (Real.exp_pos r).le
  have hML : L ≤ M := by dsimp [M]; linarith
  have hMp : p.B ≤ M := by dsimp [M]; linarith
  have hMJ : 2 * p.B ^ 3 ≤ M := by dsimp [M]; linarith
  have hMexp : 4 * Real.exp r ≤ M := by dsimp [M]; linarith
  have hMcol : 2 * (B * (ell : ℝ)) ≤ M := by dsimp [M]; linarith
  refine ⟨M, hM, ?_⟩
  intro d d' t hgrid hside ht hd hd' hT
  let x (e : EdgeOf Lattice) := finePlace d.g e.1
  let y (e : EdgeOf Lattice) := coarsePlace d.g e.1
  let z := coarsePlace d.g
  have hside1 : (1 : ℝ) ≤ d.g.side := by rw [hside]; exact he
  have hxy : (fun e f => ‖x e - y f‖) =
      (fun e f => d.g.centreDist e.1 f.1 / d.g.side) :=
    funext fun e => funext fun f => mixedPlace_dist d.grid.lawful e.1 f.1
  have hTb (s : StepInput A p a B) (hs : s.g = d.g) :
      KernelLe (fun e f : EdgeOf Lattice => ‖x e - y f‖) r s.T M M := by
    have hh := edgeMap_full (s.map_bound_narrow hra) [] (by simp)
    have hfun : (fun e f : EdgeOf Lattice => s.T (e.1, e.2) f) = s.T := by
      funext e f; cases e; rfl
    simp only [latticeDiff, hfun, List.length_nil, Nat.add_zero, pow_one, hs, hside] at hh
    have hrow : B / (ell : ℝ) ≤ M := (div_le_self hB.le he).trans (by
      have hh := mul_le_mul_of_nonneg_left he hB.le
      linarith)
    have hcol := hMcol
    have hh' := ObsEnergy.kernel_mono hh hrow hcol
    rw [hxy, hside]
    exact hh'
  have hTd : KernelLe (fun e f : EdgeOf Lattice => ‖x e - y f‖) r (d.T - d'.T)
      (M*t) (M*t) := by
    have h := cost_weaken hT (fun e f => mul_le_mul_of_nonneg_right hra
      (div_nonneg (Real.sqrt_nonneg _) (Nat.cast_nonneg _)))
    rw [hxy]
    exact ObsEnergy.kernel_mono h (mul_le_mul_of_nonneg_right hML ht)
      (mul_le_mul_of_nonneg_right hML ht)
  have hPair {β β' : EdgeCoef} {k : ℝ} (hk : 0 ≤ k) (hkM : k ≤ M)
      (hβ : β.DistLe 0 p.c p.B) (hβ' : β'.DistLe 0 p.c p.B)
      (hdβ : β.DistLe β' p.c (k*t)) :
      KernelPair y y r t (edgeKer β) (edgeKer β') M M M M := by
    have he (e f : EdgeOf Lattice) : r * ‖y e - y f‖ ≤ p.c * euclNorm (e.1 - f.1) := by
      change r * ‖coarsePlace d.g e.1 - coarsePlace d.g f.1‖ ≤ _
      rw [coarsePlace_dist d.grid.lawful]
      exact mul_le_mul_of_nonneg_right hrc (Real.sqrt_nonneg _)
    exact ⟨hr.le, ht, hM.le, hM.le, hM.le, hM.le,
      ObsEnergy.kernel_mono (cost_weaken (kernel_bound hβ) he) hMp hMp,
      ObsEnergy.kernel_mono (cost_weaken (kernel_bound hβ') he) hMp hMp,
      ObsEnergy.kernel_mono (cost_weaken (edgeKer_kernelLe hdβ) he)
        (mul_le_mul_of_nonneg_right hkM ht) (mul_le_mul_of_nonneg_right hkM ht)⟩
  have hIf : KernelPair x x r t (edgeKer d.J) (edgeKer d'.J) M M M M := by
    have he' (i j : EdgeOf Lattice) : r * ‖x i - x j‖ ≤ r * ‖y i - y j‖ := by
      change r * ‖finePlace d.g i.1 - finePlace d.g j.1‖ ≤
        r * ‖coarsePlace d.g i.1 - coarsePlace d.g j.1‖
      rw [finePlace_dist d.grid.lawful, coarsePlace_dist d.grid.lawful]
      exact mul_le_mul_of_nonneg_left (div_le_self (Real.sqrt_nonneg _) hside1) hr.le
    have h := hPair (by positivity : 0 ≤ 2 * p.B ^ 3) hMJ
      (p.inverse _ d.form).1 (p.inverse _ d'.form).1 (p.J_diff d.form d'.form hd)
    exact ⟨hr.le, ht, hM.le, hM.le, hM.le, hM.le,
      cost_weaken h.left he', cost_weaken h.right he', cost_weaken h.difference he'⟩
  have hD : KernelLe (fun e Y => ‖y e - z Y‖) r (gradKer unitStep) M M := by
    have hh := ObsEnergy.grad_bound Periods.plane hr.le
    have he : (fun e Y => ‖y e - z Y‖) = (fun e Y => Periods.plane.dist e.1 Y) := by
      funext e Y
      exact (coarsePlace_dist d.grid.lawful e.1 Y).trans
        ((plane_dist _ _).trans (euclNorm_sub_comm _ _)).symm
    rw [he]
    exact ObsEnergy.kernel_mono hh (by linarith [Real.exp_pos r]) hMexp
  have hC : KernelLe (fun X e => ‖finePlace d.g X - x e‖) r curlKer M M := by
    have hh := curl_bound r hr.le
    have he (X : Lattice) (e : EdgeOf Lattice) :
        r * ‖finePlace d.g X - x e‖ ≤ r * euclNorm (X - e.1) := by
      rw [show x e = finePlace d.g e.1 from rfl, finePlace_dist d.grid.lawful]
      exact mul_le_mul_of_nonneg_left (div_le_self (Real.sqrt_nonneg _) hside1) hr.le
    exact ObsEnergy.kernel_mono (cost_weaken hh he) hMexp (by linarith [Real.exp_pos r])
  exact ⟨⟨hr.le, ht, hM.le, hM.le, hM.le, hM.le, hTb d rfl, hTb d' hgrid.symm, hTd⟩,
    hIf,
    hPair (by positivity) hMJ (p.inverse _ d.form').1 (p.inverse _ d'.form').1
      (p.J_diff d.form' d'.form' hd'),
    hPair hpB.le hMp (p.lift _ d.form').bound (p.lift _ d'.form').bound
      (p.diff _ _ t d.form' d'.form' hd'),
    (KernelPair.const hr.le ht hM.le hM.le hD).weaken hr.le le_rfl le_rfl le_rfl hM.le hM.le,
    (KernelPair.const hr.le ht hM.le hM.le hC).weaken hr.le le_rfl le_rfl le_rfl hM.le hM.le⟩

end SigmaModel.ObsIsometry
