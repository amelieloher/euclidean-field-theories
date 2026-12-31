module

public import YMFlow.M1.Proofs.Fluctuation.Axial
public import YMFlow.Lib.Misc.Misc13
import YMFlow.Lib.Poly.Poly01
import YMFlow.Lib.Resolvent.Resolvent01
public import YMFlow.Lib.Taylor.Taylor20

/-!
# Statement 4.9(iii): independence of `ψ` and of the tree (helper of Fluctuation)
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.Fluctuation

open YMFlow

theorem mem_nearR {R : ℕ} {S : Finset (Link ℤ)} {e : Link ℤ} (he : e ∈ S) {x : Pt ℤ}
    (h : ∀ l, |x l - e.1 l| ≤ (R : ℤ)) : x ∈ Lib.Taylor.nearPts R S := by
  unfold Lib.Taylor.nearPts
  refine Finset.mem_biUnion.2 ⟨e, he, Finset.mem_image.2 ⟨x - e.1, ?_, by abel⟩⟩
  exact Fintype.mem_piFinset.2 fun l => Finset.mem_Icc.2 (abs_le.1 (h l))

/-- A function with support in a finite set, as a finitely supported function. -/
def finOf (φ : Pt ℤ → ℝ) (S : Finset (Pt ℤ)) (h : ∀ x, φ x ≠ 0 → x ∈ S) : Pt ℤ →₀ ℝ :=
  Finsupp.ofSupportFinite φ (S.finite_toSet.subset fun x hx => h x hx)

theorem cell_close {b : ℕ} (hb : 1 ≤ b) {u v : ℤ} (h : u / (b : ℤ) = v / (b : ℤ)) :
    |u - v| ≤ (b : ℤ) := by
  have hb' : (0 : ℤ) < b := by exact_mod_cast hb
  have h1 := Int.emod_add_mul_ediv u b
  have h2 := Int.emod_add_mul_ediv v b
  have h3 := Int.emod_nonneg u hb'.ne'
  have h4 := Int.emod_lt_of_pos u hb'
  have h5 := Int.emod_nonneg v hb'.ne'
  have h6 := Int.emod_lt_of_pos v hb'
  rw [h] at h1
  rw [abs_le]; constructor <;> nlinarith

/-! ## Independence of `ψ` -/

/-- The difference of the gradient terms of two kernels `ψ`. -/
def dchi (p : BlockParams) (ψ' : Link ℤ → ℝ) (A : Field ℤ ℝ) (y : Pt ℤ) : ℝ :=
  ∑ f ∈ ballLinks (p.R₀ * p.b), (ψ' f - p.ψ f) * A (f.1 + coarseZ p.b y, f.2)

theorem Tb_psi (p : BlockParams) (ψ' : Link ℤ → ℝ) (A : Field ℤ ℝ) :
    ({ p with ψ := ψ' } : BlockParams).Tb A = p.Tb A + grad (dchi p ψ' A) := by
  funext e
  simp only [BlockParams.Tb, TbarM, dchi, grad, Link.tgt, smul_eq_mul, sub_mul,
    Finset.sum_sub_distrib, Pi.add_apply]
  ring

theorem bar_dchi_support {p : BlockParams} (hb : 1 ≤ p.b) (ψ' : Link ℤ → ℝ) (A : Link ℤ →₀ ℝ)
    (x : Pt ℤ) (hx : Lib.Misc.bar p.b (dchi p ψ' ⇑A) x ≠ 0) : x ∈ Lib.Taylor.nearPts (p.R₀ * p.b + p.b) A.support := by
  have hb' : (0 : ℤ) < p.b := by exact_mod_cast hb
  unfold Lib.Misc.bar dchi at hx
  obtain ⟨f, hf, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
  have hA : A (f.1 + coarseZ p.b (fun α => x α / (p.b : ℤ)), f.2) ≠ 0 := fun h0 => hne (by rw [h0, mul_zero])
  refine mem_nearR (Finsupp.mem_support_iff.2 hA) fun l => ?_
  have h1 := Lib.Resolvent.abs_ball_le hf l
  have h2 := Int.emod_add_mul_ediv (x l) p.b
  have h3 := Int.emod_nonneg (x l) hb'.ne'
  have h4 := Int.emod_lt_of_pos (x l) hb'
  simp only [Pi.add_apply, coarseZ]
  rw [abs_le] at h1 ⊢
  rw [Nat.cast_add]
  constructor <;> linarith

/-- The block-constant gauge function of the change of `ψ`. -/
def barF {p : BlockParams} (hb : 1 ≤ p.b) (ψ' : Link ℤ → ℝ) (A : Link ℤ →₀ ℝ) : Pt ℤ →₀ ℝ :=
  finOf (Lib.Misc.bar p.b (dchi p ψ' ⇑A)) _ (bar_dchi_support hb ψ' A)

/-! ## Independence of the tree -/

theorem cellTree_local {b : ℕ} {τ : Set (Link ℤ)} (hτ : _root_.YMFlow.Fluctuation.CellTree b τ) (A : Field ℤ ℝ) {φ : Pt ℤ → ℝ}
    (hφ : (∀ y, φ (coarseZ b y) = 0) ∧ ∀ e ∈ τ, grad φ e = A e) (x : Pt ℤ) (hx : φ x ≠ 0) :
    ∃ e ∈ τ, (∀ l, e.1 l / (b : ℤ) = x l / (b : ℤ)) ∧ A e ≠ 0 := by
  classical
  by_contra hcon
  push Not at hcon
  set φ' : Pt ℤ → ℝ := fun z => if ∀ l, z l / (b : ℤ) = x l / (b : ℤ) then 0 else φ z
  have h' : (∀ y, φ' (coarseZ b y) = 0) ∧ ∀ e ∈ τ, grad φ' e = A e := by
    refine ⟨fun y => ?_, fun e he => ?_⟩
    · simp only [φ']; split_ifs
      · rfl
      · exact hφ.1 y
    · have hsame := hτ.1 e he
      by_cases hc : ∀ l, e.1 l / (b : ℤ) = x l / (b : ℤ)
      · have hc' : ∀ l, e.tgt l / (b : ℤ) = x l / (b : ℤ) := fun l => (hsame l).symm.trans (hc l)
        simp only [grad, φ', if_pos hc, if_pos hc', sub_self]
        exact (hcon e he hc).symm
      · have hc' : ¬ ∀ l, e.tgt l / (b : ℤ) = x l / (b : ℤ) := fun h =>
          hc fun l => (hsame l).trans (h l)
        simp only [grad, φ', if_neg hc, if_neg hc']
        exact hφ.2 e he
  obtain ⟨φ0, _, huniq⟩ := hτ.2.2 A
  have e1 := huniq φ hφ
  have e2 := huniq φ' h'
  have : φ x = φ' x := by rw [e1, e2]
  rw [this] at hx
  simp [φ'] at hx

/-- The potential of a finitely supported field on the cell tree, finitely supported. -/
theorem cellTree_pot {b : ℕ} (hb : 1 ≤ b) {τ : Set (Link ℤ)} (hτ : _root_.YMFlow.Fluctuation.CellTree b τ) (A : Link ℤ →₀ ℝ) :
    ∃ φ : Pt ℤ →₀ ℝ, (∀ y, φ (coarseZ b y) = 0) ∧ ∀ e ∈ τ, grad ⇑φ e = A e := by
  obtain ⟨φ, hφ, _⟩ := hτ.2.2 ⇑A
  have hS : ∀ x, φ x ≠ 0 → x ∈ Lib.Taylor.nearPts b A.support := fun x hx => by
    obtain ⟨e, _, hc, hA⟩ := cellTree_local hτ ⇑A hφ x hx
    exact mem_nearR (Finsupp.mem_support_iff.2 hA) fun l => cell_close hb (hc l).symm
  exact ⟨finOf φ _ hS, hφ.1, hφ.2⟩

namespace KData

variable {K : Kern} (G : Lib.Misc.KData K)
include G

/-- `stepInf` for `ψ` is at most `stepInf` for `ψ'`. -/
theorem stepInf_psi_le (p : BlockParams) (hb : 1 ≤ p.b) (hg : TbGrad p) (ψ' : Link ℤ → ℝ)
    (B : Field ℤ ℝ) (hB : Memℓ2 B) :
    stepInf p K B ≤ stepInf ({ p with ψ := ψ' } : BlockParams) K B := by
  refine (YMFlow.M1.Fluctuation.KData.le_stepInf G) ({ p with ψ := ψ' } : BlockParams) hb B hB fun A _ => ?_
  have hE := (YMFlow.M1.Fluctuation.KData.energy_add_grad G) p B ⇑A (Lib.Poly.memℓ2_finsupp A) (barF hb ψ' A)
  have hT : p.Tb (grad ⇑(barF hb ψ' A)) = grad (dchi p ψ' ⇑A) := by
    rw [hg]
    congr 1
    funext y
    show Lib.Misc.bar p.b (dchi p ψ' ⇑A) (coarseZ p.b y) = _
    exact bar_coarse hb _ y
  have hM := (YMFlow.M1.Fluctuation.KData.stepInf_le G) p hb hg B hB _ (Lib.Misc.memℓ2_add (Lib.Poly.memℓ2_finsupp A) (memℓ2_grad (barF hb ψ' A)))
  rw [hE, hT] at hM
  unfold stepEnergy
  rw [Tb_psi, ← sub_sub]
  exact hM

theorem prime_psi (p : BlockParams) (hb : 1 ≤ p.b) (hg : TbGrad p) (ψ' : Link ℤ → ℝ)
    (hψ : ∀ φ : Pt ℤ → ℝ, TbarM p.b p.r p.R₀ ψ' (grad φ) = grad fun y => φ (coarseZ p.b y)) :
    K.prime { p with ψ := ψ' } = K.prime p := by
  have hg' : TbGrad ({ p with ψ := ψ' } : BlockParams) := hψ
  have key : ∀ B : Field ℤ ℝ, Memℓ2 B → stepInf ({ p with ψ := ψ' } : BlockParams) K B =
      stepInf p K B := fun B hB => le_antisymm
    ((YMFlow.M1.Fluctuation.KData.stepInf_psi_le G) ({ p with ψ := ψ' } : BlockParams) hb hg' p.ψ B hB)
    ((YMFlow.M1.Fluctuation.KData.stepInf_psi_le G) p hb hg ψ' B hB)
  have hu : ∀ e, Memℓ2 (unitField e) := fun e => by
    have := Lib.Poly.memℓ2_finsupp (Finsupp.single e (1 : ℝ))
    rwa [Finsupp.single_eq_pi_single] at this
  funext f f'
  unfold Kern.prime
  rw [key _ (Lib.Misc.memℓ2_add (hu f) (hu f')), key _ (hu f), key _ (hu f')]

theorem tree_indep (p : BlockParams) (hb : 1 ≤ p.b) (hg : TbGrad p) {τ : Set (Link ℤ)}
    (hτ : _root_.YMFlow.Fluctuation.CellTree p.b τ) (B : Field ℤ ℝ) (hB : Memℓ2 B) :
    (⨅ A : {A : Field ℤ ℝ // Memℓ2 A ∧ ∀ e ∈ τ, A e = 0}, stepEnergy p K B A.1) =
      stepInf p K B := by
  haveI : Nonempty {A : Field ℤ ℝ // Memℓ2 A ∧ ∀ e ∈ τ, A e = 0} :=
    ⟨⟨0, by simp [Memℓ2], fun _ _ => rfl⟩⟩
  have hbdd : BddBelow (Set.range fun A : {A : Field ℤ ℝ // Memℓ2 A ∧ ∀ e ∈ τ, A e = 0} =>
      stepEnergy p K B A.1) := Setup.bddBelow_of fun A => (YMFlow.M1.Fluctuation.KData.energy_nonneg G) p B A.1 A.2.1
  refine le_antisymm ((YMFlow.M1.Fluctuation.KData.le_stepInf G) p hb B hB fun A _ => ?_)
    (le_ciInf fun A => (YMFlow.M1.Fluctuation.KData.stepInf_le G) p hb hg B hB A.1 A.2.1)
  obtain ⟨φ, hφ0, hφ⟩ := cellTree_pot hb hτ A
  have hE := (YMFlow.M1.Fluctuation.KData.energy_add_grad G) p B ⇑A (Lib.Poly.memℓ2_finsupp A) (-φ)
  have hT : p.Tb (grad ⇑(-φ)) = 0 := by
    rw [hg]
    funext e
    simp [grad, hφ0]
  rw [hT, sub_zero] at hE
  have hmem : Memℓ2 (⇑A + grad ⇑(-φ)) := Lib.Misc.memℓ2_add (Lib.Poly.memℓ2_finsupp A) (memℓ2_grad _)
  have hv : ∀ e ∈ τ, (⇑A + grad ⇑(-φ)) e = 0 := fun e he => by
    have h1 := hφ e he
    simp only [Pi.add_apply, grad, Finsupp.coe_neg, Pi.neg_apply] at h1 ⊢
    rw [← h1]; ring
  have := ciInf_le hbdd ⟨_, hmem, hv⟩
  simp only at this
  rw [hE] at this
  unfold stepEnergy
  exact this

end KData

end YMFlow.M1.Fluctuation
