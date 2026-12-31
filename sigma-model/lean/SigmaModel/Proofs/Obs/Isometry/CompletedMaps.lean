module

public import SigmaModel.Proofs.Obs.Isometry.CompletionStep

/-!
# Exact step kernels defined by the positive decomposition,
Isometry, L932–L945 and L1002–L1011.
-/

public section
namespace SigmaModel.ObsIsometry

open ObsFold
local infixr:75 " ⬝ " => kerMul
local postfix:max "ᵀ" => kerT

noncomputable section

variable {A : ℕ → ℝ} {F : FormClass} {p : PreliminaryFamily F} {a B lam : ℝ}
  (d : DefectFamily A p a B) {q : CorrectedFamily p lam} (R : RootFamily q)
  (first : Bool) (s : StepInput A p a B)

@[expose] def inputRoot : EdgeCoef :=
  if first then edgeScalar √(1 - R.c₀) else R.root s.κ

@[expose] def fineTall : RowOf Lattice → EdgeOf Lattice → ℝ :=
  tall R.c₀ (edgeKer (inputRoot R first s))

@[expose] def coarseTall : RowOf Lattice → EdgeOf Lattice → ℝ :=
  tall R.c₀ (edgeKer (R.root s.κ'))

@[expose] def fineInv : EdgeOf Lattice → EdgeOf Lattice → ℝ :=
  edgeKer (correctedInv (if first then 0 else lam) s.J)

@[expose] def coarseInv : EdgeOf Lattice → EdgeOf Lattice → ℝ :=
  edgeKer (correctedInv lam s.J')

@[expose] def plaquetteFactor : Lattice → EdgeOf Lattice → ℝ :=
  convKer (scalarRoot (d.a₂ lam first s)) ⬝ (curlKer ⬝ edgeKer s.J')

@[expose] def completedOps : StepOps Lattice Lattice where
  cov := s.C
  pred := s.g.pred s.C
  avg := s.g.avg
  root := edgeKer (inputRoot R first s)
  root' := edgeKer (R.root s.κ')
  isoM := Sum.elim (fineTall R first s ⬝ (fineInv (lam := lam) first s ⬝
    (s.T ⬝ (coarseTall R s)ᵀ))) ((coarseTall R s ⬝ gradKer unitStep)ᵀ)
  isoN := Sum.elim (kerOne - coarseTall R s ⬝ (coarseInv (lam := lam) s ⬝ (coarseTall R s)ᵀ))
    (plaquetteFactor (lam := lam) d first s ⬝ (coarseTall R s)ᵀ)

theorem input_root_data (hfirst : first = true → s.κ = laplaceForm) :
    (inputRoot R first s).IsRoot s.κ R.c₀ R.c R.B := by
  cases first with
  | false => exact R.data s.κ s.form
  | true =>
    have h := hfirst rfl
    simpa only [inputRoot, ite_true, h] using R.first

theorem fine_tall_gram (hfirst : first = true → s.κ = laplaceForm) :
    (fineTall R first s)ᵀ ⬝ fineTall R first s =
      if first then kerOne else edgeKer (q.β s.κ) := by
  cases first
  · exact R.gram s.κ s.form
  · exact tall_gram_initial R.c₀_pos.le R.c₀_lt.le

theorem fine_inv_identity (hfirst : first = true → s.κ = laplaceForm) :
    fineInv (lam := lam) first s ⬝ ((fineTall R first s)ᵀ ⬝ fineTall R first s) = kerOne := by
  rw [fine_tall_gram R first s hfirst]
  cases first
  · exact q.inv s.κ s.form
  · have hk := hfirst rfl
    have he : edgeKer s.J = kerOne := by
      change edgeKer (p.J s.κ) = _
      rw [hk, p.J_base (hk ▸ s.form), edgeKer_scalar, one_smul]
    simp only [fineInv, ite_true, correctedInv, zero_smul, add_zero]
    rw [he, kerMul_one_left]

theorem fine_tall_grad (hfirst : first = true → s.κ = laplaceForm) :
    ((fineTall R first s)ᵀ ⬝ fineTall R first s) ⬝ gradKer unitStep =
      edgeKer s.β ⬝ gradKer unitStep := by
  rw [fine_tall_gram R first s hfirst]
  cases first
  · exact q.gradient s.κ s.form
  · have hk := hfirst rfl
    have he : edgeKer s.β = kerOne := by
      change edgeKer (p.β s.κ) = _
      rw [hk, p.base, edgeKer_scalar, one_smul]
    simp [he]

theorem fine_inv_abs : AbsBound (fineInv (lam := lam) first s) := by
  rw [fineInv, correctedInv_kernel p.c_pos.le (p.inverse _ s.form).1]
  exact s.J_abs.add (abs_smul (correction_abs s.J_abs curl_abs) _)

include q in
theorem coarse_inv_abs : AbsBound (coarseInv (lam := lam) s) :=
  kernel_abs q.a_pos.le (q.inv_bound _ s.form')

theorem exact_completedOps (ha : 0 ≤ a) (hfirst : first = true → s.κ = laplaceForm)
    {b M : ℝ} (hb : 0 < b)
    (hS : FormDistLe (scalarRoot (d.a₂ lam first s)) 0 b M)
    (hs : ∀ z, scalarRoot (d.a₂ lam first s) (-z) = scalarRoot (d.a₂ lam first s) z)
    (hsq : convKer (scalarRoot (d.a₂ lam first s)) ⬝
      convKer (scalarRoot (d.a₂ lam first s)) = convKer (d.a₂ lam first s)) :
    (completedOps d R first s).IsExact unitStep unitStep R.c₀ := by
  obtain ⟨md⟩ := map_data d R ha first s hb hS hs hsq
  have hF : md.Fker = plaquetteFactor (lam := lam) d first s := md.formula
  have hA := R.gram s.κ' s.form'
  have hAc : AbsBound (coarseTall R s) :=
    tall_abs R.c₀ (kernel_abs R.c_pos.le (R.data s.κ' s.form').bound)
  have hAf : AbsBound (fineTall R first s) := tall_abs R.c₀ (kernel_abs R.c_pos.le
    (input_root_data R first s hfirst).bound)
  let E : CompletionData (EdgeOf Lattice) (EdgeOf Lattice) Lattice Lattice
      (RowOf Lattice) (RowOf Lattice) Lattice :=
    { A := fineTall R first s
      A' := coarseTall R s
      I := fineInv (lam := lam) first s
      I' := coarseInv (lam := lam) s
      T := s.T
      D := gradKer unitStep
      D' := gradKer unitStep
      P := s.g.pred s.C
      Q := s.g.avg
      F := plaquetteFactor (lam := lam) d first s
      absA := hAf
      absA' := hAc
      absI := fine_inv_abs (lam := lam) first s
      absI' := coarse_inv_abs (q := q) s
      absT := s.absT ha
      absD := ObsTorus.grad_abs
      absD' := ObsTorus.grad_abs
      absP := s.absP
      absQ := avg_abs s.grid
      absF := hF ▸ md.absF
      symmI := (coef_symm_iff _).mp
        (correctedInv_symm p.c_pos.le (p.inverse _ s.form).1 (p.J_symm s.form))
      symmI' := (coef_symm_iff _).mp
        (correctedInv_symm p.c_pos.le (p.inverse _ s.form').1 (p.J_symm s.form'))
      inv := fine_inv_identity (lam := lam) R first s hfirst
      inv' := by
        rw [coarseTall, hA]
        exact q.inv _ s.form'
      edge := s.map_grad
      edge' := by
        rw [coarseTall, hA, q.gradient _ s.form',
          ← kerMul_assoc (s.absT ha) s.β'_abs ObsTorus.grad_abs,
          ← kerMul_assoc (hAf.transpose.mul hAf).2 ObsTorus.grad_abs s.absP,
          fine_tall_grad R first s hfirst]
        exact s.map_pred
      defect := hF ▸ md.fact
      curl := by
        rw [coarseTall, hA, ← hF]
        exact md.curl }
  exact completed_exact s.grid s.form s.cov R.c_pos.le R.c₀_pos.le
    (input_root_data R first s hfirst) (R.data _ s.form') E
    rfl rfl rfl rfl rfl rfl

end
end SigmaModel.ObsIsometry
