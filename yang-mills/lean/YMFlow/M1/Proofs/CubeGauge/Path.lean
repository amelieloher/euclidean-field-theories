module

public import YMFlow.M1.Statements.Energy
public import YMFlow.Lib.Misc.Misc10

/-!
# Statement 5.11 (CubeGauge): the path products of a corner cube

On a torus of side `L`, `pt z n = z + n` for `n : Dir → ℕ`; `pathProd U z n` is the product of `U` along the path
from `z` to `z + n` which goes `n 0` steps in direction `0`, then `n 1` steps in direction `1`, and so on.
-/

@[expose] public section

namespace YMFlow.M1.CubeGauge

open YMFlow

variable {N : ℕ} {L : ℕ+}

/-- The point `z + n` of the torus. -/
def pt (z : Pt (Torus L)) (n : Dir → ℕ) : Pt (Torus L) := fun k => z k + (n k : Torus L)

/-- The product of `U` along `m` steps in direction `k` from `x`. -/
def seg (U : Field (Torus L) (SU N)) (x : Pt (Torus L)) (k : Dir) : ℕ → SU N
  | 0 => 1
  | m + 1 => seg U x k m * U (x + Pi.single k (m : Torus L), k)

/-- The coordinates of `n` below `k`, the others replaced by `0`. -/
def trunc (n : Dir → ℕ) (k : Dir) : Dir → ℕ := fun j => if j < k then n j else 0

/-- The path product from `z` to `z + n`. -/
def pathProd (U : Field (Torus L) (SU N)) (z : Pt (Torus L)) (n : Dir → ℕ) : SU N :=
  seg U (pt z (trunc n 0)) 0 (n 0) * seg U (pt z (trunc n 1)) 1 (n 1) *
    seg U (pt z (trunc n 2)) 2 (n 2) * seg U (pt z (trunc n 3)) 3 (n 3)

theorem pt_add_unit (z : Pt (Torus L)) (n : Dir → ℕ) (l : Dir) :
    pt z (n + Pi.single l 1) = pt z n + unit l := by
  funext k
  by_cases h : k = l
  · subst h; simp [pt, unit]; ring
  · simp [pt, unit, h]

theorem seg_succ (U : Field (Torus L) (SU N)) (x : Pt (Torus L)) (k : Dir) (m : ℕ) :
    seg U x k (m + 1) = seg U x k m * U (x + Pi.single k (m : Torus L), k) := rfl

theorem trunc_zero (n : Dir → ℕ) : trunc n 0 = 0 := by
  funext j; simp [trunc]

theorem pt_zero (z : Pt (Torus L)) : pt z 0 = z := by
  funext k; simp [pt]

theorem seg_zero (U : Field (Torus L) (SU N)) (x : Pt (Torus L)) (k : Dir) : seg U x k 0 = 1 := rfl

theorem trunc_add_single {k l : Dir} (h : k ≤ l) (n : Dir → ℕ) :
    trunc (n + Pi.single l 1) k = trunc n k := by
  funext j
  by_cases hj : j < k
  · have : j ≠ l := fun e => absurd (e ▸ hj) (not_lt.mpr h)
    simp [trunc, hj, this]
  · simp [trunc, hj]

/-- The step lemma: if `n` vanishes above `l`, the path to `n + e_l` is the path to `n` and the last link. -/
theorem pathProd_step (U : Field (Torus L) (SU N)) (z : Pt (Torus L)) (n : Dir → ℕ) (l : Dir)
    (hn : ∀ m, l < m → n m = 0) :
    pathProd U z (n + Pi.single l 1) = pathProd U z n * U (pt z n, l) := by
  fin_cases l
  · have h1 := hn 1 (by decide)
    have h2 := hn 2 (by decide)
    have h3 := hn 3 (by decide)
    have : pt z n = z + Pi.single 0 (n 0 : Torus L) := by
      funext k; fin_cases k <;> simp [pt, h1, h2, h3]
    simp [pathProd, seg_succ, this, trunc_zero, pt_zero, seg_zero, h1, h2, h3]
  · have h2 := hn 2 (by decide)
    have h3 := hn 3 (by decide)
    have : pt z n = pt z (trunc n 1) + Pi.single 1 (n 1 : Torus L) := by
      funext k; fin_cases k <;> simp [pt, trunc, h2, h3]
    simp [pathProd, seg_succ, this, trunc_add_single (show (0 : Dir) ≤ 1 by decide),
      trunc_add_single (show (1 : Dir) ≤ 1 by decide), seg_zero, h2, h3]
    simp only [mul_assoc]
  · have h3 := hn 3 (by decide)
    have : pt z n = pt z (trunc n 2) + Pi.single 2 (n 2 : Torus L) := by
      funext k; fin_cases k <;> simp [pt, trunc, h3]
    simp [pathProd, seg_succ, this, trunc_add_single (show (0 : Dir) ≤ 2 by decide),
      trunc_add_single (show (1 : Dir) ≤ 2 by decide),
      trunc_add_single (show (2 : Dir) ≤ 2 by decide), seg_zero, h3]
    simp only [mul_assoc]
  · have : pt z n = pt z (trunc n 3) + Pi.single 3 (n 3 : Torus L) := by
      funext k; fin_cases k <;> simp [pt, trunc]
    simp [pathProd, seg_succ, this, trunc_add_single (show (0 : Dir) ≤ 3 by decide),
      trunc_add_single (show (1 : Dir) ≤ 3 by decide),
      trunc_add_single (show (2 : Dir) ≤ 3 by decide),
      trunc_add_single (show (3 : Dir) ≤ 3 by decide)]
    simp only [mul_assoc]

/-- The holonomy of the loop: the path to `z + n`, the link `(z + n, i)`, the path to `z + n + e_i` back. -/
def loop (U : Field (Torus L) (SU N)) (z : Pt (Torus L)) (n : Dir → ℕ) (i : Dir) : SU N :=
  pathProd U z n * U (pt z n, i) * (pathProd U z (n + Pi.single i 1))⁻¹

theorem loop_zero (U : Field (Torus L) (SU N)) (z : Pt (Torus L)) (n : Dir → ℕ) (i : Dir)
    (hn : ∀ m, i < m → n m = 0) : loop U z n i = 1 := by
  simp [loop, pathProd_step U z n i hn]

theorem loop_succ (U : Field (Torus L) (SU N)) (z : Pt (Torus L)) (n : Dir → ℕ) (i l : Dir)
    (hil : i < l) (hn : ∀ m, l < m → n m = 0) :
    loop U z (n + Pi.single l 1) i =
      (pathProd U z n * (hol U (pt z n, ⟨(i, l), hil⟩))⁻¹ * (pathProd U z n)⁻¹) * loop U z n i := by
  have h1 := pathProd_step U z n l hn
  have h2 := pathProd_step U z (n + Pi.single i 1) l (fun m hm => by
    have : i ≠ m := ne_of_lt (hil.trans hm)
    simp [this, hn m hm])
  have h3 : n + Pi.single l 1 + Pi.single i 1 = n + Pi.single i 1 + Pi.single l 1 := add_right_comm _ _ _
  unfold loop
  rw [h3, h2, h1, pt_add_unit, pt_add_unit]
  simp only [hol]
  group

theorem loop_bound (F : Lib.Misc.SUAbs N) (d : ℕ) (δ : ℝ) (U : Field (Torus L) (SU N)) (z : Pt (Torus L))
    (i : Dir)
    (hpl : ∀ (m : Dir → ℕ) (l : Dir) (hil : i < l), (∀ k, m k < d) → m i + 1 < d → m l + 1 < d →
      absSU (hol U (pt z m, ⟨(i, l), hil⟩)) ≤ δ):
    ∀ (s : ℕ) (n : Dir → ℕ), (∑ m ∈ Finset.univ.filter (i < ·), n m) = s → (∀ k, n k < d) →
      n i + 1 < d → absSU (loop U z n i) ≤ s * δ := by
  intro s
  induction s with
  | zero =>
    intro n hs _ _
    have h0 : ∀ m, i < m → n m = 0 := fun m hm => by
      have := (Finset.sum_eq_zero_iff.mp hs) m (by simp [hm])
      exact this
    rw [loop_zero U z n i h0]
    simp [F.one]
  | succ s ih =>
    intro n hs hd hi
    have hex : ∃ m, i < m ∧ n m ≠ 0 := by
      by_contra hcon
      push Not at hcon
      have : (∑ m ∈ Finset.univ.filter (i < ·), n m) = 0 :=
        Finset.sum_eq_zero fun m hm => hcon m (by simpa using hm)
      omega
    obtain ⟨m0, hm0, hn0⟩ := hex
    obtain ⟨l, hlS, hlmax⟩ := Finset.exists_max_image (Finset.univ.filter (fun m => n m ≠ 0))
      (fun m => m) ⟨m0, by simpa using hn0⟩
    have hnl : n l ≠ 0 := by simpa using hlS
    have hil : i < l := lt_of_lt_of_le hm0 (hlmax m0 (by simpa using hn0))
    have hup : ∀ m, l < m → n m = 0 := fun m hm => by
      by_contra h
      exact absurd (hlmax m (by simpa using h)) (not_le.mpr hm)
    set n' : Dir → ℕ := Function.update n l (n l - 1) with hn'
    have hdec : n = n' + Pi.single l 1 := by
      funext k
      by_cases hk : k = l
      · subst hk; simp [hn']; omega
      · simp [hn', hk]
    have hn'k : ∀ k, n' k ≤ n k := fun k => by
      by_cases hk : k = l
      · subst hk; simp [hn']
      · simp [hn', hk]
    have hsum : (∑ m ∈ Finset.univ.filter (i < ·), n' m) = s := by
      have : (∑ m ∈ Finset.univ.filter (i < ·), n m) =
          (∑ m ∈ Finset.univ.filter (i < ·), n' m) + 1 := by
        conv_lhs => rw [hdec]
        simp only [Pi.add_apply, Finset.sum_add_distrib]
        congr 1
        rw [Finset.sum_eq_single l]
        · simp
        · intro b _ hb; simp [hb]
        · intro h; exact absurd (by simpa using hil) h
      omega
    have hup' : ∀ m, l < m → n' m = 0 := fun m hm => by
      have := hn'k m; rw [hup m hm] at this; omega
    have hpl' := hpl n' l hil (fun k => lt_of_le_of_lt (hn'k k) (hd k))
      (lt_of_le_of_lt (by have := hn'k i; omega) hi)
      (by have := hd l; simp [hn'] ; omega)
    have key := loop_succ U z n' i l hil hup'
    rw [← hdec] at key
    rw [key]
    have ih' := ih n' hsum (fun k => lt_of_le_of_lt (hn'k k) (hd k))
      (lt_of_le_of_lt (by have := hn'k i; omega) hi)
    calc absSU ((pathProd U z n' * (hol U (pt z n', ⟨(i, l), hil⟩))⁻¹ * (pathProd U z n')⁻¹) *
          loop U z n' i)
        ≤ absSU (pathProd U z n' * (hol U (pt z n', ⟨(i, l), hil⟩))⁻¹ * (pathProd U z n')⁻¹) +
          absSU (loop U z n' i) := F.sub _ _
      _ ≤ δ + s * δ := by
        rw [F.conj, F.inv]; exact add_le_add hpl' ih'
      _ = (↑(s + 1) : ℝ) * δ := by push_cast; ring

end YMFlow.M1.CubeGauge
