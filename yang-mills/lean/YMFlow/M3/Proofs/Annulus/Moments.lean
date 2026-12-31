module

public import YMFlow.M3.Proofs.Annulus.OnePiece

/-!
# l.annulus, helper: the first moments of the vertices at `t = 0` (B:988, l.vertex (ii))

`Mo δ α 0 = 𝔠(α) m(δ)`, `m(δ)_{b,a} = Σ_σ sgn σ [i_{σ0} = i_{σ2}][σ0 = b][a = i_{σ1}]` with the directions
`i = dirs δ` of the slots (`vertex_facts` (3) with `k = single b (single a 1)`).
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.Annulus

variable {N : ℕ}

/-- The geometric first moment of a shape. -/
def mvec (δ : D3) : Fin 3 → Dir → ℝ :=
  ∑ σ : Equiv.Perm (Fin 3), ((Equiv.Perm.sign σ : ℤ) : ℝ) •
    (if dirs δ (σ 0) = dirs δ (σ 2) then (Pi.single (σ 0) (Pi.single (dirs δ (σ 1)) 1) : Fin 3 → Dir → ℝ)
      else 0)

lemma vth_single (δ : D3) (s : Pt ℤ × Pt ℤ) (b : Fin 3) (a : Dir) :
    vth ((0 : Pt ℤ), δ.1) δ.2.1 δ.2.2 (Pi.single b (Pi.single a 1)) s = offE δ s b a := by
  unfold vth
  rw [Finset.sum_eq_single b (fun b' _ hb' => by simp [Pi.single_eq_of_ne hb'])
    (fun h => absurd (Finset.mem_univ b) h)]
  rw [Finset.sum_eq_single a (fun a' _ ha' => by simp [Pi.single_eq_of_ne ha'])
    (fun h => absurd (Finset.mem_univ a) h)]
  simp [offE, cen, shp]

variable {c₀ : ℝ} {Cj : ℕ → ℝ}

/-- **The first moments at `t = 0`.** -/
lemma Mo_zero (W : LocalTerms N c₀ Cj) (X : Lie N) (δ : D3) (α : Fin 3 → LieIdx N)
    (hs : Summable fun s => |wgt W X δ α 0 s| * (1 + ‖offE δ s‖) ^ 3)
    (h3 : ∀ k : Fin 3 → Dir → ℝ,
      ∑' x, Phi3 W X 0 (vcfg ((0 : Pt ℤ), δ.1) δ.2.1 δ.2.2 x) (bas α) * vth ((0 : Pt ℤ), δ.1) δ.2.1 δ.2.2 k x =
        ∑ σ : Equiv.Perm (Fin 3), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
          (if (![δ.1, δ.2.1, δ.2.2] : Fin 3 → Dir) (σ 0) = (![δ.1, δ.2.1, δ.2.2] : Fin 3 → Dir) (σ 2) then
            k (σ 0) ((![δ.1, δ.2.1, δ.2.2] : Fin 3 → Dir) (σ 1)) else 0) * cfrak (bas α 0) (bas α 1) (bas α 2)) :
    Mo W X δ α 0 = cComp (α 0) (α 1) (α 2) • mvec δ := by
  have hS : Summable fun s => wgt W X δ α 0 s • offE δ s := summable_smul hs
  funext b a
  unfold Mo
  rw [tsum_apply hS, tsum_apply (Pi.summable.1 hS b)]
  have e1 : ∀ s, (wgt W X δ α 0 s • offE δ s) b a =
      Phi3 W X 0 (vcfg ((0 : Pt ℤ), δ.1) δ.2.1 δ.2.2 s) (bas α) *
        vth ((0 : Pt ℤ), δ.1) δ.2.1 δ.2.2 (Pi.single b (Pi.single a 1)) s := fun s => by
    rw [vth_single]
    simp [wgt, taylorCoeff, shp]
  simp only [e1]
  rw [h3]
  simp only [mvec, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have hd : (![δ.1, δ.2.1, δ.2.2] : Fin 3 → Dir) = dirs δ := rfl
  rw [hd]
  split_ifs
  · simp only [Pi.single_apply]
    have : cComp (α 0) (α 1) (α 2) = cfrak (bas α 0) (bas α 1) (bas α 2) := rfl
    rw [this]
    by_cases h1 : b = σ 0
    · subst h1
      by_cases h2 : a = dirs δ (σ 1)
      · subst h2; simp [mul_comm]
      · simp [h2, Ne.symm h2]
    · simp [h1, Ne.symm h1]
  · simp

end YMFlow.M3.Proofs.Annulus
