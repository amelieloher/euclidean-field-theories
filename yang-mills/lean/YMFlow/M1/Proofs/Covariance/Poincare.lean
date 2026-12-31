module

public import YMFlow.M1.Proofs.Covariance.Gauge
public import YMFlow.M1.Defs.Lemmas
public import YMFlow.Lib.Graphs.Graphs03
import YMFlow.Lib.Misc.Misc01

/-!
# Covariance: a closed one-form on `ℤ⁴` is a gradient

The antiderivative along the axes, one coordinate after the other.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.Covariance

open YMFlow

/-- The discrete antiderivative on `ℤ` vanishing at `0`. -/
def cum (g : ℤ → ℝ) : ℤ → ℝ
  | Int.ofNat n => ∑ s ∈ Finset.range n, g s
  | Int.negSucc n => -∑ s ∈ Finset.range (n + 1), g (-1 - s)

theorem cum_zero (g : ℤ → ℝ) : cum g 0 = 0 := by
  show ∑ s ∈ Finset.range 0, g s = 0
  simp

theorem cum_succ (g : ℤ → ℝ) (t : ℤ) : cum g (t + 1) = cum g t + g t := by
  rcases t with n | n
  · have : (Int.ofNat n + 1 : ℤ) = Int.ofNat (n + 1) := rfl
    rw [this]
    show ∑ s ∈ Finset.range (n + 1), g s = ∑ s ∈ Finset.range n, g s + g (Int.ofNat n)
    rw [Finset.sum_range_succ]
    simp
  · rcases n with _ | n
    · have : (Int.negSucc 0 + 1 : ℤ) = 0 := rfl
      rw [this, cum_zero]
      show 0 = -∑ s ∈ Finset.range (0 + 1), g (-1 - s) + g (Int.negSucc 0)
      simp
    · have : (Int.negSucc (n + 1) + 1 : ℤ) = Int.negSucc n := by omega
      rw [this]
      show -∑ s ∈ Finset.range (n + 1), g (-1 - s) =
        -∑ s ∈ Finset.range (n + 1 + 1), g (-1 - s) + g (Int.negSucc (n + 1))
      rw [Finset.sum_range_succ (fun s : ℕ => g (-1 - (s : ℤ))) (n + 1)]
      have h2 : g (Int.negSucc (n + 1)) = g (-1 - ((n + 1 : ℕ) : ℤ)) := by
        congr 1
        omega
      rw [h2]
      ring

theorem cum_unique {g : ℤ → ℝ} {c : ℤ → ℝ} (h0 : c 0 = 0) (hs : ∀ t, c (t + 1) = c t + g t) :
    c = cum g := by
  funext t
  induction t using Int.induction_on with
  | zero => rw [h0, cum_zero]
  | succ n ih => rw [hs, cum_succ, ih]
  | pred n ih =>
    have h1 := hs (-(n : ℤ) - 1)
    have h2 := cum_succ g (-(n : ℤ) - 1)
    have h3 : (-(n : ℤ) - 1 + 1) = -(n : ℤ) := by ring
    rw [h3] at h1 h2
    linarith

theorem cum_add (g g' : ℤ → ℝ) : cum (fun s => g s + g' s) = fun t => cum g t + cum g' t :=
  (cum_unique (by simp [cum_zero]) fun t => by rw [cum_succ, cum_succ]; ring).symm

theorem cum_diff (h : ℤ → ℝ) : cum (fun s => h (s + 1) - h s) = fun t => h t - h 0 :=
  (cum_unique (by simp) fun t => by ring).symm

/-- The antiderivative along the axis `α`, from the point `Qp x α`. -/
def Gc (f : Field ℤ ℝ) (x : Pt ℤ) (α : Dir) : ℝ :=
  cum (fun s : ℤ => f (Lib.Graphs.offPt x α + s • unit α, α)) (x α)

/-- The potential. -/
def psi (f : Field ℤ ℝ) (x : Pt ℤ) : ℝ := ∑ α, Gc f x α

theorem Qp_add_unit (x : Pt ℤ) (β : Dir) (n : ℕ) :
    Lib.Graphs.offPt (x + unit β) n = Lib.Graphs.offPt x n + if (β : ℕ) < n then unit β else 0 := by
  by_cases h : (β : ℕ) < n
  · rw [if_pos h]
    funext l
    simp only [Lib.Graphs.offPt, Pi.add_apply, Lib.Misc.unit_apply]
    by_cases hl : l = β
    · subst hl
      simp [h]
    · have hne : (l : ℕ) ≠ (β : ℕ) := fun h' => hl (Fin.ext h')
      simp [hl]
  · rw [if_neg h, add_zero]
    funext l
    simp only [Lib.Graphs.offPt, Pi.add_apply, Lib.Misc.unit_apply]
    by_cases hl' : (l : ℕ) < n
    · have hl : l ≠ β := fun h' => h (h' ▸ hl')
      simp [hl, hl']
    · simp [hl']

theorem Qp_succ (x : Pt ℤ) (α : Dir) : Lib.Graphs.offPt x α + (x α) • unit α = Lib.Graphs.offPt x ((α : ℕ) + 1) := by
  funext l
  simp only [Lib.Graphs.offPt, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Lib.Misc.unit_apply]
  by_cases hl : l = α
  · subst hl
    simp
  · have hne : (l : ℕ) ≠ (α : ℕ) := fun h' => hl (Fin.ext h')
    rw [if_neg hl, mul_zero, add_zero]
    by_cases h : (l : ℕ) < α
    · rw [if_pos h, if_pos (by omega)]
    · rw [if_neg h, if_neg (by omega)]

theorem Qp_four (x : Pt ℤ) : Lib.Graphs.offPt x 4 = x := by
  funext l
  simp [Lib.Graphs.offPt]

theorem add_unit_apply (x : Pt ℤ) (β α : Dir) :
    ((x + unit β : Pt ℤ) α) = x α + if α = β then 1 else 0 := by
  simp [Lib.Misc.unit_apply]

theorem Gc_diff {f : Field ℤ ℝ}
    (hc : ∀ (y : Pt ℤ) (i j : Dir), i ≠ j →
      f (y, i) + f (y + unit i, j) = f (y + unit j, i) + f (y, j))
    (x : Pt ℤ) (β α : Dir) :
    Gc f (x + unit β) α - Gc f x α =
      if α = β then f (Lib.Graphs.offPt x ((α : ℕ) + 1), β)
      else if β < α then f (Lib.Graphs.offPt x ((α : ℕ) + 1), β) - f (Lib.Graphs.offPt x α, β) else 0 := by
  unfold Gc
  rcases lt_trichotomy α β with hlt | heq | hgt
  · have h1 : Lib.Graphs.offPt (x + unit β) α = Lib.Graphs.offPt x α := by
      rw [Qp_add_unit, if_neg (by simpa using hlt.le), add_zero]
    have h2 : ((x + unit β : Pt ℤ) α) = x α := by
      rw [add_unit_apply, if_neg hlt.ne, add_zero]
    rw [h1, h2, if_neg hlt.ne, if_neg (not_lt.2 hlt.le)]
    ring
  · subst heq
    have h1 : Lib.Graphs.offPt (x + unit α) α = Lib.Graphs.offPt x α := by
      rw [Qp_add_unit, if_neg (lt_irrefl _), add_zero]
    have h2 : ((x + unit α : Pt ℤ) α) = x α + 1 := by
      rw [add_unit_apply, if_pos rfl]
    rw [h1, h2, cum_succ, if_pos rfl, Qp_succ]
    ring
  · have h1 : Lib.Graphs.offPt (x + unit β) α = Lib.Graphs.offPt x α + unit β := by
      rw [Qp_add_unit, if_pos (by simpa using hgt)]
    have h2 : ((x + unit β : Pt ℤ) α) = x α := by
      rw [add_unit_apply, if_neg hgt.ne', add_zero]
    rw [h1, h2, if_neg hgt.ne', if_pos hgt]
    set h : ℤ → ℝ := fun s => f (Lib.Graphs.offPt x α + s • unit α, β) with hh
    have hfun : (fun s : ℤ => f (Lib.Graphs.offPt x α + unit β + s • unit α, α)) =
        fun s => f (Lib.Graphs.offPt x α + s • unit α, α) + (h (s + 1) - h s) := by
      funext s
      have := hc (Lib.Graphs.offPt x α + s • unit α) α β hgt.ne'
      have e1 : Lib.Graphs.offPt x α + s • unit α + unit α = Lib.Graphs.offPt x α + (s + 1) • unit α := by
        rw [add_smul, one_smul, add_assoc]
      have e2 : Lib.Graphs.offPt x α + s • unit α + unit β = Lib.Graphs.offPt x α + unit β + s • unit α := by
        rw [add_right_comm]
      rw [e1, e2] at this
      simp only [hh]
      linarith
    rw [hfun, cum_add _ _, cum_diff]
    simp only [hh, zero_smul, add_zero, Qp_succ]
    ring

theorem psi_diff {f : Field ℤ ℝ}
    (hc : ∀ (y : Pt ℤ) (i j : Dir), i ≠ j →
      f (y, i) + f (y + unit i, j) = f (y + unit j, i) + f (y, j))
    (x : Pt ℤ) (β : Dir) : psi f (x + unit β) - psi f x = f (x, β) := by
  unfold psi
  rw [← Finset.sum_sub_distrib]
  simp only [Gc_diff hc, Fin.sum_univ_four]
  have h4 := Qp_four x
  fin_cases β <;> simp [Fin.lt_def] <;> rw [h4]

/-- A closed one-form on `ℤ⁴` is a gradient. -/
theorem exists_potential {f : Field ℤ ℝ}
    (hc : ∀ (y : Pt ℤ) (i j : Dir), i ≠ j →
      f (y, i) + f (y + unit i, j) = f (y + unit j, i) + f (y, j)) :
    ∃ ψ : Pt ℤ → ℝ, grad ψ = f := by
  refine ⟨psi f, funext fun e => ?_⟩
  obtain ⟨x, β⟩ := e
  exact psi_diff hc x β

theorem closed_of_curl {f : Field ℤ ℝ} (h : ∀ q, curl f q = 0) (y : Pt ℤ) (i j : Dir) (hij : i ≠ j) :
    f (y, i) + f (y + unit i, j) = f (y + unit j, i) + f (y, j) := by
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · have := h (y, ⟨(i, j), hlt⟩)
    simp only [curl] at this
    linarith
  · have := h (y, ⟨(j, i), hgt⟩)
    simp only [curl] at this
    linarith

/-- A curl-free Lie-valued field on `ℤ⁴` is a gradient. -/
theorem lie_potential {N : ℕ} {B : Field ℤ (Lie N)}
    (h : ∀ (q : Plaq ℤ) (a : LieIdx N), curl (fun e => inner ℝ (lieBasis N a) (B e)) q = 0) :
    ∃ ψ : Pt ℤ → Lie N, B = grad ψ := by
  have h1 : ∀ a : LieIdx N, ∃ ψ : Pt ℤ → ℝ, grad ψ = fun e => inner ℝ (lieBasis N a) (B e) :=
    fun a => exists_potential (closed_of_curl (h · a))
  choose ψa hψa using h1
  refine ⟨fun x => ∑ a, ψa a x • lieBasis N a, funext fun e => ?_⟩
  have h2 : ∀ a, ψa a e.tgt - ψa a e.1 = inner ℝ (lieBasis N a) (B e) := fun a =>
    congrFun (hψa a) e
  simp only [grad, ← Finset.sum_sub_distrib, ← sub_smul, h2]
  exact ((lieBasis N).sum_repr' (B e)).symm

end YMFlow.M1.Covariance
