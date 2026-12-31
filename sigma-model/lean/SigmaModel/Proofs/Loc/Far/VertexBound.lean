module

public import SigmaModel.Proofs.Loc.Far.Cube
public import SigmaModel.Proofs.Loc.Far.RotationVertices
public import SigmaModel.Defs.Loc.RegionTree

/-! A two-site rectangle estimate gives a bound on the signed spin cube (L3010, L3017). -/

public section

namespace SigmaModel.LocFar

open Classical

private theorem updateTime {r : ℕ} (s : Fin r → Bool) (j : Fin r) (w : Bool) (t : ℝ) :
    (fun k => if Function.update s j w k then t else 0) =
      Function.update (fun k => if s k then t else 0) j (if w then t else 0) := by
  funext k
  by_cases h : k = j
  · subst k
    simp
  · simp [Function.update_of_ne h]

/-- In each Boolean rectangle the opposite vertices are obtained by changing just the two
specified sites, even if the word has other rotations at either site. -/
theorem flowCubeBound {G : Type} {n : ℕ} (w : LocWord G n) (hw : w.IsUnit)
    (q : Config G n) (i j : Fin w.length) (hne : (w.get i).1 ≠ (w.get j).1)
    {t ε u A : ℝ} (ht : 0 ≤ t) (hsize : w.length * t ≤ ε * u / 8) (hA : 0 ≤ A)
    (f : Config G n → ℝ)
    (hrect : ∀ (p : Config G n) (v z : Sph n),
      let x := (w.get i).1
      let y := (w.get j).1
      LocRegionNear q p ε u → LocRegionNear q (Function.update p x v) ε u →
      LocRegionNear q (Function.update p y z) ε u →
      LocRegionNear q (Function.update (Function.update p x v) y z) ε u →
      |rectangle f p x y v z| ≤ A) :
    |∑ s : Fin w.length → Bool, (∏ k, if s k then (1 : ℝ) else -1) *
      f (locSpinFlow w (fun k => if s k then t else 0) q)| ≤ 2 ^ w.length * A := by
  let x := (w.get i).1
  let y := (w.get j).1
  let F (s : Fin w.length → Bool) := locSpinFlow w (fun k => if s k then t else 0) q
  have hn : ∀ s, LocRegionNear q (F s) ε u := by
    intro s k
    exact (flowDisplacement w hw (fun m => if s m then t else 0)
      (fun m => by cases s m <;> simp [ht]) q k).trans hsize
  have he (s : Fin w.length → Bool) (k : Fin w.length) (v : Bool) :
      F (Function.update s k v) = Function.update (F s) (w.get k).1
        (F (Function.update s k v) (w.get k).1) := by
    simp only [F, updateTime]
    exact flow_update w hw _ k _ q
  apply cubeSum_le_of_rectangles i j hA
  intro s
  let si := Function.update s i (!s i)
  let sj := Function.update s j (!s j)
  let sij := Function.update si j (!si j)
  have hij : i ≠ j := fun e => hne (e ▸ rfl)
  have eqi : F si = Function.update (F s) x (F si x) := he s i _
  have eqj : F sj = Function.update (F s) y (F sj y) := he s j _
  have eqij : F sij = Function.update (F si) y (F sj y) := by
    have h : sij = Function.update sj i (!s i) := by
      dsimp [sij, si, sj]
      rw [Function.update_of_ne (Ne.symm hij), Function.update_comm hij]
    have hs : F sij y = F sj y := by
      rw [h, he sj i, Function.update_of_ne (Ne.symm hne)]
    calc
      _ = Function.update (F si) y (F sij y) := he si j _
      _ = _ := by rw [hs]
  have hxy := hrect (F s) (F si x) (F sj y) (hn s)
    (eqi ▸ hn si) (eqj ▸ hn sj) ((eqij.trans (congrArg (fun p => Function.update p y (F sj y))
      eqi)) ▸ hn sij)
  rw [rectangle_apply] at hxy
  rw [← eqi, ← eqj, ← eqij] at hxy
  change |f (F s) - f (F si) - f (F sj) + f (F sij)| ≤ A
  convert hxy using 1
  congr 1
  ring

end SigmaModel.LocFar
