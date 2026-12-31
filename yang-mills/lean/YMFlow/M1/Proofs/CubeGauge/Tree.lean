module

public import YMFlow.M1.Proofs.CubeGauge.Path
public import YMFlow.Lib.Misc.Misc10

/-!
# Statement 5.11 (CubeGauge): the gauge transformation and part (i)

`gaugeT z d U` is the path product from the corner `z` on the cube, `1` outside; it is continuous in `U`, and
`gaugeAct (gaugeT z d U) U` is `loop` on the links of the cube, bounded by `3 d δ` (`cube_links`).
-/

@[expose] public section

namespace YMFlow.M1.CubeGauge

open YMFlow
open YMFlow.CubeGauge (InCornerCube)

variable {N : ℕ} {L : ℕ+}

/-- The coordinates of `x - z` as natural numbers. -/
def cubeCoord (z x : Pt (Torus L)) : Dir → ℕ := fun k => (x k - z k).val

open scoped Classical in
/-- The gauge transformation: the path product from the corner `z` to `x` if `x` is in the cube, `1` outside. -/
noncomputable def gaugeT (z : Pt (Torus L)) (d : ℕ) (U : Field (Torus L) (SU N)) : Gauge (Torus L) N :=
  fun x => if InCornerCube z d x then pathProd U z (cubeCoord z x) else 1

theorem continuous_seg (x : Pt (Torus L)) (k : Dir) (m : ℕ) :
    Continuous fun U : Field (Torus L) (SU N) => seg U x k m := by
  induction m with
  | zero => exact continuous_const
  | succ m ih => exact ih.mul (continuous_apply _)

theorem continuous_pathProd (z : Pt (Torus L)) (n : Dir → ℕ) :
    Continuous fun U : Field (Torus L) (SU N) => pathProd U z n := by
  unfold pathProd
  exact (((continuous_seg _ _ _).mul (continuous_seg _ _ _)).mul (continuous_seg _ _ _)).mul
    (continuous_seg _ _ _)

theorem continuous_gaugeT (z : Pt (Torus L)) (d : ℕ) :
    Continuous (gaugeT (N := N) z d) := by
  refine continuous_pi fun x => ?_
  unfold gaugeT
  by_cases h : InCornerCube z d x
  · simpa [h] using continuous_pathProd (N := N) z (cubeCoord z x)
  · simp [h]; exact continuous_const

theorem pt_cubeCoord (z x : Pt (Torus L)) : pt z (cubeCoord z x) = x := by
  funext k; simp [pt, cubeCoord]

theorem cubeCoord_pt (z : Pt (Torus L)) (m : Dir → ℕ) (hm : ∀ k, m k < L) :
    cubeCoord z (pt z m) = m := by
  funext k
  simp [cubeCoord, pt, ZMod.val_natCast, Nat.mod_eq_of_lt (hm k)]

theorem inCornerCube_pt (z : Pt (Torus L)) (d : ℕ) (m : Dir → ℕ) (hd : d ≤ L) (hm : ∀ k, m k < d) :
    InCornerCube z d (pt z m) := by
  intro k
  have := hm k
  have h2 : (pt z m k - z k).val = m k := by
    simp [pt, ZMod.val_natCast, Nat.mod_eq_of_lt (lt_of_lt_of_le this hd)]
  rw [h2]; exact this

theorem lt_of_inCornerCube (z : Pt (Torus L)) (d : ℕ) (m : Dir → ℕ) (hm : ∀ k, m k < L)
    (h : InCornerCube z d (pt z m)) : ∀ k, m k < d := by
  intro k
  have := h k
  have h2 : (pt z m k - z k).val = m k := by
    simp [pt, ZMod.val_natCast, Nat.mod_eq_of_lt (hm k)]
  rwa [h2] at this

theorem gaugeT_pt (z : Pt (Torus L)) (d : ℕ) (hd : d ≤ L) (U : Field (Torus L) (SU N))
    (m : Dir → ℕ) (hm : ∀ k, m k < d) : gaugeT z d U (pt z m) = pathProd U z m := by
  have h := inCornerCube_pt z d m hd hm
  simp [gaugeT, h, cubeCoord_pt z m (fun k => lt_of_lt_of_le (hm k) hd)]

theorem lt_add_single {d : ℕ} {m : Dir → ℕ} (i : Dir) (hm : ∀ k, m k < d) (hi : m i + 1 < d) :
    ∀ k, (m + (Pi.single i 1 : Dir → ℕ)) k < d := by
  intro k
  by_cases h : k = i
  · subst h; simpa using hi
  · simpa [h] using hm k

theorem plaqWithin_pt (z : Pt (Torus L)) (d : ℕ) (hd : d ≤ L) (m : Dir → ℕ) (i l : Dir)
    (hil : i < l) (hm : ∀ k, m k < d) (hi : m i + 1 < d) (hl : m l + 1 < d) :
    PlaqWithin (InCornerCube z d) (pt z m, ⟨(i, l), hil⟩) := by
  have h1 := inCornerCube_pt z d m hd hm
  have h2 := inCornerCube_pt z d _ hd (lt_add_single i hm hi)
  have h3 := inCornerCube_pt z d _ hd (lt_add_single l hm hl)
  have h4 := inCornerCube_pt z d _ hd (lt_add_single l (lt_add_single i hm hi)
    (by have : i ≠ l := hil.ne; simpa [this.symm] using hl))
  rw [pt_add_unit] at h2 h3 h4
  rw [pt_add_unit] at h4
  intro k
  fin_cases k <;> simp [Plaq.links, Link.tgt, h1, h2, h3, h4, add_right_comm]

theorem card_filter_lt_le (i : Dir) : (Finset.univ.filter (i < ·)).card ≤ 3 := by
  revert i; decide

/-- Part (i): the links of the cube. -/
theorem cube_links (F : Lib.Misc.SUAbs N) (z : Pt (Torus L)) (d : ℕ) (hd : 2 * d < L) (δ : ℝ)
    (hδ : 0 ≤ δ) (U : Field (Torus L) (SU N))
    (hU : ∀ p : Plaq (Torus L), PlaqWithin (InCornerCube z d) p → absSU (hol U p) ≤ δ) :
    ∀ f ∈ linksWithin (InCornerCube z d), absSU (gaugeAct (gaugeT z d U) U f) ≤ 3 * d * δ := by
  rintro ⟨x, i⟩ ⟨hx, ht⟩
  have hdL : d ≤ L := by omega
  set n := cubeCoord z x with hn
  have hxn : x = pt z n := (pt_cubeCoord z x).symm
  have hnd : ∀ k, n k < d := fun k => hx k
  have hnL : ∀ k, n k < L := fun k => lt_of_lt_of_le (hnd k) hdL
  have ht' : InCornerCube z d (pt z (n + Pi.single i 1)) := by
    rw [pt_add_unit, ← hxn]; exact ht
  have hnd' : n i + 1 < d := by
    have := lt_of_inCornerCube z d _ (fun k => by
      by_cases h : k = i
      · have := hnd i; simp [h]; omega
      · simp [h]; exact hnL k) ht' i
    simpa using this
  have hloop : gaugeAct (gaugeT z d U) U (x, i) = loop U z n i := by
    have h1 := gaugeT_pt z d hdL U n hnd
    have h2 := gaugeT_pt z d hdL U (n + Pi.single i 1) (lt_add_single i hnd hnd')
    rw [pt_add_unit] at h2
    simp only [gaugeAct, Link.tgt, loop]
    rw [hxn, h1, h2]
  rw [hloop]
  have hb := loop_bound F d δ U z i (fun m l hil hm hmi hml => hU _
    (plaqWithin_pt z d hdL m i l hil hm hmi hml)) _ n rfl hnd hnd'
  refine hb.trans ?_
  have hs : ((∑ m ∈ Finset.univ.filter (i < ·), n m : ℕ) : ℝ) ≤ 3 * d := by
    have : (∑ m ∈ Finset.univ.filter (i < ·), n m) ≤ 3 * d :=
      calc (∑ m ∈ Finset.univ.filter (i < ·), n m)
          ≤ (Finset.univ.filter (i < ·)).card * d :=
            Finset.sum_le_card_nsmul _ _ _ (fun m _ => (hnd m).le)
        _ ≤ 3 * d := Nat.mul_le_mul_right _ (card_filter_lt_le i)
    exact_mod_cast this
  nlinarith

end YMFlow.M1.CubeGauge
