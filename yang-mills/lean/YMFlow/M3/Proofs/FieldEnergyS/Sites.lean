module

public import YMFlow.M3.Proofs.FieldEnergyS.Chart
public import YMFlow.M2.Statements.Heat
public import YMFlow.Lib.Torus.Torus03
public import YMFlow.Lib.LatticeSym.LatticeSym03
public import YMFlow.Lib.Ward.RL1

/-!
# l.fieldenergy, Part B: sums over the labels of a sequence of tori and their limits on `ℤ⁴` (B:75)

`Lft I J`: labels `J m` on the torus number `m`, labels `I` on `ℤ⁴`, the projection and a lift which is its inverse on
every fixed label for large `m`. `Lft.tannery`: sums over `J m` dominated through the lift converge to the sum over `I`.
`Sys L`: labels with a point, lifted to the representatives of least absolute value. Kernels `t m n i j` (`n ≤ 2`, the
order of a Taylor coefficient) with the bound `Dec a θ M`: `D e^{Mθ(|i| + d(i,j)) - a d(i,j)}`; they are closed
under the product `cv` (`Dec.cv`), and the product is continuous under the passage to `ℤ⁴` (`Cvg.cv`).
-/

@[expose] public section

noncomputable section

open Filter Topology

namespace YMFlow.M3.Proofs.FieldEnergyS

namespace Lft

variable {I : Type} {J : ℕ → Type} (S : YMFlow.Lib.Critical.Lft I J)

/-- Tuples of labels. -/
def pi (k : ℕ) : YMFlow.Lib.Critical.Lft (Fin k → I) fun m => Fin k → J m where
  pr m i r := S.pr m (i r)
  lf m j r := S.lf m (j r)
  pr_lf m j := funext fun r => S.pr_lf m (j r)
  lf_ev i := by
    filter_upwards [eventually_all.2 fun r => S.lf_ev (i r)] with m hm
    exact funext hm

end Lft

section Kernels

variable {L : ℕ → ℕ+} {I I' I'' : Type} {J J' J'' : ℕ → Type}

theorem dT_triangle (S : YMFlow.Lib.Critical.Sys L I J) (S' : YMFlow.Lib.Critical.Sys L I' J') (S'' : YMFlow.Lib.Critical.Sys L I'' J'') (m : ℕ) (i : J m) (j : J' m)
    (k : J'' m) : YMFlow.Lib.Critical.dT S S'' m i k ≤ YMFlow.Lib.Critical.dT S S' m i j + YMFlow.Lib.Critical.dT S' S'' m j k := by
  unfold YMFlow.Lib.Critical.dT
  exact_mod_cast YMFlow.Lib.LatticeSym.pdist_triangle_HeatOps (S.posT m i) (S'.posT m j) (S''.posT m k)

variable {S : YMFlow.Lib.Critical.Sys L I J} {S' : YMFlow.Lib.Critical.Sys L I' J'} {S'' : YMFlow.Lib.Critical.Sys L I'' J''} {a θ M M' : ℝ}

/-- **The product of two families of kernels.** -/
theorem Dec.cv {t : ∀ m, ℕ → J m → J' m → ℝ} {t' : ∀ m, ℕ → J' m → J'' m → ℝ} (h : YMFlow.Lib.Critical.Dec S S' a θ M t)
    (h' : YMFlow.Lib.Critical.Dec S' S'' a θ M' t') (hθ : 0 < θ) (hM : 0 ≤ M) (hM' : 0 ≤ M') (ha : (M + M' + 1) * θ ≤ a) :
    YMFlow.Lib.Critical.Dec S S'' a θ (M + M' + 1) fun m => YMFlow.Lib.Critical.cv (t m) (t' m) := by
  obtain ⟨D, hD, h⟩ := h
  obtain ⟨D', hD', h'⟩ := h'
  have hC := S'.sE_nonneg θ
  refine ⟨3 * (D * D') * S'.sE θ, by positivity, ?_⟩
  filter_upwards [h, h'] with m hm hm' n hn i k
  have hb : ∀ j, |∑ p ∈ Finset.antidiagonal n, t m p.1 i j * t' m p.2 j k| ≤
      (3 * (D * D') * YMFlow.Lib.Critical.wE a θ (M + M' + 1) (S.nT m i) (YMFlow.Lib.Critical.dT S S'' m i k)) * Real.exp (-(θ * S'.nT m j)) := by
    intro j
    have hW := YMFlow.Lib.Critical.wE_mul (a := a) (M := M) hθ.le hM hM' ha (YMFlow.Lib.Critical.nT_le_add S S' m i j) (YMFlow.Lib.Critical.dT_nonneg S' S'' m j k)
      (dT_triangle S S' S'' m i j k)
    refine (YMFlow.Lib.Critical.cv_term_le hn hD hD' (YMFlow.Lib.Critical.wE_pos _ _ _ _ _).le (fun n hn => hm n hn i j) (fun n hn => hm' n hn j k)
      hW).trans (le_of_eq (by ring))
  have h3 : 0 ≤ 3 * (D * D') * YMFlow.Lib.Critical.wE a θ (M + M' + 1) (S.nT m i) (YMFlow.Lib.Critical.dT S S'' m i k) :=
    mul_nonneg (by positivity) (YMFlow.Lib.Critical.wE_pos _ _ _ _ _).le
  exact (S'.abs_sum_le hθ m _ _ h3 hb).trans (le_of_eq (by ring))

/-- The transpose of a family of kernels. -/
theorem Dec.swap {t : ∀ m, ℕ → J m → J' m → ℝ} (h : YMFlow.Lib.Critical.Dec S S' a θ M t) (hθ : 0 ≤ θ) (hM : 0 ≤ M) :
    YMFlow.Lib.Critical.Dec S' S a θ (2 * M) fun m n j i => t m n i j := by
  obtain ⟨D, hD, h⟩ := h
  refine ⟨D, hD, h.mono fun m hm n hn j i => (hm n hn i j).trans (mul_le_mul_of_nonneg_left ?_ hD)⟩
  have h1 := YMFlow.Lib.Critical.nT_le_add S' S m j i
  have h2 := YMFlow.Lib.Critical.dT_comm S S' m i j
  have h3 := YMFlow.Lib.Critical.dT_nonneg S' S m j i
  have h4 := S'.nT_nonneg m j
  unfold YMFlow.Lib.Critical.wE
  rw [h2, Real.exp_le_exp]
  have h5 : M * θ * (S.nT m i + YMFlow.Lib.Critical.dT S' S m j i) ≤ M * θ * (2 * (S'.nT m j + YMFlow.Lib.Critical.dT S' S m j i)) := by
    gcongr; linarith
  linarith

theorem Cvg.swap {t : ∀ m, ℕ → J m → J' m → ℝ} {u : ℕ → I → I' → ℝ} (c : YMFlow.Lib.Critical.Cvg S S' t u) :
    YMFlow.Lib.Critical.Cvg S' S (fun m n j i => t m n i j) fun n j i => u n i j := fun n hn j i => c n hn i j

end Kernels

end YMFlow.M3.Proofs.FieldEnergyS
