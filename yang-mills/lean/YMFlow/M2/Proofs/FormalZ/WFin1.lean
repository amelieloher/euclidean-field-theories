module

public import YMFlow.M2.Proofs.FormalZ.WMu
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Distributions.Gaussian.Fernique
public import YMFlow.M1.Defs.Lemmas
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import YMFlow.M2.Statements.Heat
public import Mathlib.Logic.Equiv.Fin.Basic

/-!
# x.formalz, helper (`PartWick`): kernels supported on finitely many fine links

A family of kernels on mixed slots which vanishes unless every slot is a fine link `ι x` of a set `Fi'` (`SuppF`)
is the family `restr ι P` on `Fi'` (no coarse slots). `Sym`, `𝓛`, the heat semigroup preserve the support and
commute with the restriction (the sums over the fine links in the contractions only see `Fi'`), and `S_J` is a
finite sum over `Fi'`.
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open Function

namespace YMFlow.M2.Proofs.FormalZ

open YMFlow YMFlow.M2

variable {N : ℕ} {Fi Co Fi' : Type}

/-- The slots of `Fi'` as slots of `Fi`. -/
def liftK (ι : Fi' → Fi) {d : ℕ} (s : Fin d → MSlot Fi' Empty N) : Fin d → MSlot Fi Co N :=
  fun i => (Sum.map ι Empty.elim (s i).1, (s i).2)

/-- Every slot is a fine link of the image of `ι`. -/
def InR (ι : Fi' → Fi) {d : ℕ} (s : Fin d → MSlot Fi Co N) : Prop := ∀ i, ∃ x, (s i).1 = Sum.inl (ι x)

/-- The kernel vanishes off the slots of the image of `ι`. -/
def SuppK (ι : Fi' → Fi) {d : ℕ} (F : MKern Fi Co N d) : Prop := ∀ s, ¬ InR ι s → F s = 0

/-- The family of kernels on `Fi'`. -/
def restr (ι : Fi' → Fi) (P : MFam Fi Co N) : MFam Fi' Empty N := fun d s => P d (liftK ι s)

theorem inR_perm (ι : Fi' → Fi) {d : ℕ} (s : Fin d → MSlot Fi Co N) (σ : Equiv.Perm (Fin d)) (h : InR ι (s ∘ σ)) :
    InR ι s := fun i => by simpa using h (σ.symm i)

theorem suppK_sym (ι : Fi' → Fi) {d : ℕ} {F : MKern Fi Co N d} (hF : SuppK ι F) : SuppK ι F.sym := by
  intro s hs
  unfold MKern.sym
  rw [Finset.sum_eq_zero fun σ _ => hF _ fun h => hs (inR_perm ι s σ h), mul_zero]

theorem inR_traceArg (ι : Fi' → Fi) {d : ℕ} (t : Fi × Fi × LieIdx N) (s : Fin d → MSlot Fi Co N)
    (h : InR ι (traceArg t s)) : (∃ x, t.1 = ι x) ∧ (∃ y, t.2.1 = ι y) ∧ InR ι s := by
  refine ⟨?_, ?_, fun i => ?_⟩
  · obtain ⟨x, hx⟩ := h 0
    exact ⟨x, by simpa [traceArg] using hx⟩
  · obtain ⟨x, hx⟩ := h 1
    exact ⟨x, by simpa [traceArg] using hx⟩
  · obtain ⟨x, hx⟩ := h i.succ.succ
    exact ⟨x, by simpa [traceArg] using hx⟩

theorem liftK_traceArg (ι : Fi' → Fi) {d : ℕ} (t : Fi' × Fi' × LieIdx N) (s : Fin d → MSlot Fi' Empty N) :
    liftK (Co := Co) ι (traceArg t s) = traceArg (ι t.1, ι t.2.1, t.2.2) (liftK ι s) := by
  funext i
  refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun k => ?_) j) i <;> simp [liftK, traceArg]

theorem tmap_injective {ι : Fi' → Fi} (hι : Injective ι) :
    Injective fun t : Fi' × Fi' × LieIdx N => (ι t.1, ι t.2.1, t.2.2) := by
  intro t t' h
  simp only [Prod.mk.injEq] at h
  exact Prod.ext (hι h.1) (Prod.ext (hι h.2.1) h.2.2)

/-- `𝓛` preserves the support and commutes with the restriction. -/
theorem lapF_restr (ι : Fi' → Fi) (hι : Injective ι) (Γ : Fi → Fi → ℝ) (P : MFam Fi Co N)
    (hP : ∀ d, SuppK ι (P d)) :
    (∀ d, SuppK ι (MFam.lapF Γ P d)) ∧
      restr ι (MFam.lapF Γ P) = MFam.lapF (fun x y => Γ (ι x) (ι y)) (restr ι P) := by
  have hs := fun d => suppK_sym ι (hP d)
  refine ⟨fun d s hs' => ?_, ?_⟩
  · simp only [MFam.lapF, MKern.lap, MKern.trace]
    rw [tsum_congr fun t => by rw [hs _ _ fun h => hs' (inR_traceArg ι t s h).2.2, mul_zero], tsum_zero,
      mul_zero]
  funext d s
  simp only [restr, MFam.lapF, MKern.lap, MKern.trace]
  congr 1
  rw [← (tmap_injective (N := N) hι).tsum_eq]
  · refine tsum_congr fun t => ?_
    rw [← liftK_traceArg]
    rfl
  · intro t ht
    have h : InR ι (traceArg t (liftK (Co := Co) ι s)) := by
      by_contra hc
      exact ht (by simp only; rw [hs _ _ hc, mul_zero])
    obtain ⟨⟨x, hx⟩, ⟨y, hy⟩, -⟩ := inR_traceArg ι t _ h
    exact ⟨(x, y, t.2.2), by simp only; rw [← hx, ← hy]⟩

theorem symF_restr (ι : Fi' → Fi) (P : MFam Fi Co N) (hP : ∀ d, SuppK ι (P d)) :
    (∀ d, SuppK ι (P.symF d)) ∧ restr ι P.symF = (restr ι P).symF :=
  ⟨fun d => suppK_sym ι (hP d), rfl⟩

theorem iter_restr (ι : Fi' → Fi) (hι : Injective ι) (Γ : Fi → Fi → ℝ) (P : MFam Fi Co N)
    (hP : ∀ d, SuppK ι (P d)) : ∀ k : ℕ,
    (∀ d, SuppK ι (((MFam.lapF Γ)^[k] P) d)) ∧
      restr ι ((MFam.lapF Γ)^[k] P) = (MFam.lapF (fun x y => Γ (ι x) (ι y)))^[k] (restr ι P)
  | 0 => ⟨hP, rfl⟩
  | k + 1 => by
    obtain ⟨h1, h2⟩ := iter_restr ι hι Γ P hP k
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← h2]
    exact lapF_restr ι hι Γ _ h1

/-- The heat semigroup preserves the support and commutes with the restriction. -/
theorem heat_restr (ι : Fi' → Fi) (hι : Injective ι) (Γ : Fi → Fi → ℝ) (t : ℝ) (P : MFam Fi Co N)
    (hP : ∀ d, SuppK ι (P d)) :
    (∀ d, SuppK ι (MFam.heat Γ t P d)) ∧
      restr ι (MFam.heat Γ t P) = MFam.heat (fun x y => Γ (ι x) (ι y)) t (restr ι P) := by
  have hs := symF_restr ι P hP
  have hk := iter_restr ι hι Γ P.symF hs.1
  refine ⟨fun d s hs' => ?_, ?_⟩
  · simp only [MFam.heat]
    rw [tsum_congr fun k => by rw [(hk k).1 d s hs', mul_zero], tsum_zero]
  funext d s
  simp only [restr, MFam.heat]
  refine tsum_congr fun k => ?_
  rw [← hs.2]
  exact congrArg _ (congrFun (congrFun (hk k).2 d) s)

/-- `S_J` of a kernel supported on `Fi'` is a finite sum over `Fi'`. -/
theorem substJ_restr [DecidableEq Co] [Fintype Fi'] (ι : Fi' → Fi) (hι : Injective ι) (J : Fi → Co → ℝ) {d : ℕ}
    (H : MKern Fi Co N d) (hH : SuppK ι H) (s : Fin d → Co × LieIdx N) :
    H.substJ J s = ∑ e' : Fin d → Fi', (∏ i, J (ι (e' i)) (s i).1) *
      H (fun i => (Sum.inl (ι (e' i)), (s i).2)) := by
  have hg : Injective fun (e' : Fin d → Fi') (i : Fin d) => (Sum.inl (ι (e' i)) : Fi ⊕ Co) := by
    intro e e' h
    funext i
    exact hι (Sum.inl_injective (congrFun h i))
  unfold MKern.substJ
  rw [← hg.tsum_eq, tsum_fintype]
  · rfl
  · intro e he
    have h : InR ι (fun i => (e i, (s i).2)) := by
      by_contra hc
      exact he (by simp only [substTerm]; rw [hH _ hc, mul_zero])
    choose x hx using h
    exact ⟨x, funext fun i => (hx i).symm⟩

end YMFlow.M2.Proofs.FormalZ
