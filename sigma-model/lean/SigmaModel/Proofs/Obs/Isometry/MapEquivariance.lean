module

public import SigmaModel.Proofs.Obs.Isometry.CompletedMaps
public import SigmaModel.Proofs.Obs.Isometry.StepMirror

/-!
# Signed permutation covariance of the maps built in L1005 (Isometry,
L946 and L6699–L6704).
-/

public section
namespace SigmaModel.ObsIsometry

open ObsFold StepSymmetry

local infixr:75 " ⬝ " => kerMul
local postfix:max "ᵀ" => kerT

theorem conj_tall (e : EdgeOf Lattice ≃ EdgeOf Lattice) (s : EdgeOf Lattice → ℝ)
    (hs : ∀ e, s e * s e = 1) (c₀ : ℝ)
    {K K' : EdgeOf Lattice → EdgeOf Lattice → ℝ}
    (h : conjKernel e e s s K' = K) :
    conjKernel ((Equiv.refl (Fin 2)).prodCongr e) e (fun r => s r.2) s (tall c₀ K') =
      tall c₀ K := by
  funext r f
  obtain ⟨i, r⟩ := r
  change s r * s f * tall c₀ K' (i, e r) (e f) = _
  by_cases hi : i = 0
  · simp only [tall, hi, ite_true]
    have he := congrFun (congrFun (conj_identity e s hs) r) f
    change s r * s f * kerOne (e r) (e f) = kerOne r f at he
    rw [show s r * s f * (√c₀ * kerOne (e r) (e f)) =
      √c₀ * (s r * s f * kerOne (e r) (e f)) by ring, he]
  · simp only [tall, hi, ite_false]
    exact congrFun (congrFun h r) f

/-- Product covariance of the three nontrivial components of M and N, for
both an internal symmetry and a reflected pair of steps. -/
theorem map_conjugations {A : ℕ → ℝ} {F : FormClass} {p : PreliminaryFamily F}
    {a B lam : ℝ} {d : DefectFamily A p a B} {q : CorrectedFamily p lam}
    (R : RootFamily q) (first : Bool) (s s' : StepInput A p a B)
    (e f : EdgeOf Lattice ≃ EdgeOf Lattice) (v : Lattice ≃ Lattice)
    (se sf : EdgeOf Lattice → ℝ) (sv : Lattice → ℝ)
    (he : ∀ x, se x * se x = 1) (hf : ∀ x, sf x * sf x = 1)
    (hA : conjKernel (Equiv.prodCongr (Equiv.refl (Fin 2)) e) e (fun r => se r.2) se
      (fineTall R first s') = fineTall R first s)
    (hA' : conjKernel (Equiv.prodCongr (Equiv.refl (Fin 2)) f) f (fun r => sf r.2) sf
      (coarseTall R s') = coarseTall R s)
    (hI : conjKernel e e se se (fineInv (lam := lam) first s') = fineInv (lam := lam) first s)
    (hI' : conjKernel f f sf sf (coarseInv (lam := lam) s') = coarseInv (lam := lam) s)
    (hT : conjKernel e f se sf s'.T = s.T)
    (hF : conjKernel v f sv sf (plaquetteFactor (lam := lam) d first s') =
      plaquetteFactor (lam := lam) d first s) :
    let er := (Equiv.refl (Fin 2)).prodCongr e
    let fr := (Equiv.refl (Fin 2)).prodCongr f
    conjKernel er fr (fun r => se r.2) (fun r => sf r.2)
      (fun ρ r => (completedOps d R first s').isoM (Sum.inl ρ) r) =
        (fun ρ r => (completedOps d R first s).isoM (Sum.inl ρ) r) ∧
    conjKernel fr fr (fun r => sf r.2) (fun r => sf r.2)
      (fun ρ r => (completedOps d R first s').isoN (Sum.inl ρ) r) =
        (fun ρ r => (completedOps d R first s).isoN (Sum.inl ρ) r) ∧
    conjKernel v fr sv (fun r => sf r.2)
      (fun Y r => (completedOps d R first s').isoN (Sum.inr Y) r) =
        (fun Y r => (completedOps d R first s).isoN (Sum.inr Y) r) := by
  let er := (Equiv.refl (Fin 2)).prodCongr e
  let fr := (Equiv.refl (Fin 2)).prodCongr f
  let sr (r : RowOf Lattice) := se r.2
  let tr (r : RowOf Lattice) := sf r.2
  refine ⟨?_, ?_, ?_⟩
  · change conjKernel er fr sr tr (fineTall R first s' ⬝ (fineInv (lam := lam) first s' ⬝
      (s'.T ⬝ (coarseTall R s')ᵀ))) =
        fineTall R first s ⬝ (fineInv (lam := lam) first s ⬝ (s.T ⬝ (coarseTall R s)ᵀ))
    rw [← conj_product er e fr sr se tr he, hA,
      ← conj_product e e fr se se tr he, hI, ← conj_product e f fr se sf tr hf,
      hT, conj_transpose, hA']
  · change conjKernel fr fr tr tr (kerOne - coarseTall R s' ⬝
      (coarseInv (lam := lam) s' ⬝ (coarseTall R s')ᵀ)) =
        kerOne - coarseTall R s ⬝ (coarseInv (lam := lam) s ⬝ (coarseTall R s)ᵀ)
    rw [conj_sub, conj_identity _ _ (fun r => hf r.2),
      ← conj_product fr f fr tr sf tr hf, hA',
      ← conj_product f f fr sf sf tr hf, hI', conj_transpose, hA']
  · change conjKernel v fr sv tr (plaquetteFactor (lam := lam) d first s' ⬝ (coarseTall R s')ᵀ) =
      plaquetteFactor (lam := lam) d first s ⬝ (coarseTall R s)ᵀ
    rw [← conj_product v f fr sv sf tr hf, hF, conj_transpose, hA']

end SigmaModel.ObsIsometry
