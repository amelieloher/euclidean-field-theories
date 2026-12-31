module

public import YMFlow.M2.Proofs.Curls.Homotopy

/-!
# l.curls, several slots: the operators in one slot, centred at another one

A chain of `n` slots is a real function of `n` cubes (`Ch n`). `lift T s t` applies a one-slot operator
`T` in the slot `s`, centred at the base point of the slot `t` (06:403, "with `k_t` dependent");
`bdS s` is the boundary in the slot `s`; `S1` sums over the position of the slot `0` (the restriction
`k_1 = 0` of 06:411, on a slot of degree `0`); `ins` puts a chain of the other slots at the base point
of the last slot (06:413, `u_4`).
-/

@[expose] public section

noncomputable section

open scoped ENNReal

namespace YMFlow.M2.Proofs.Curls

open YMFlow

/-- Chains of `n` slots. -/
abbrev Ch (n : ℕ) := (Fin n → Cell) → ℝ

/-- The translate of a cube. -/
def shiftC (y : Pt ℤ) (c : Cell) : Cell := (c.1 + y, c.2)

theorem shiftC_shiftC (y z : Pt ℤ) (c : Cell) : shiftC y (shiftC z c) = shiftC (z + y) c := by
  simp [shiftC, add_assoc]

theorem shiftC_neg_shiftC (y : Pt ℤ) (c : Cell) : shiftC (-y) (shiftC y c) = c := by
  simp [shiftC]

theorem shiftC_shiftC_neg (y : Pt ℤ) (c : Cell) : shiftC y (shiftC (-y) c) = c := by
  simp [shiftC]

theorem shiftC_injective (y : Pt ℤ) : Function.Injective (shiftC y) := fun a b h => by
  simpa [shiftC_neg_shiftC] using congrArg (shiftC (-y)) h

/-- The translate of a tuple of cubes. -/
def tau {n : ℕ} (z : Pt ℤ) (cs : Fin n → Cell) : Fin n → Cell := fun s => shiftC z (cs s)

/-- Translation invariance of a chain. -/
def TI {n : ℕ} (u : Ch n) : Prop := ∀ z cs, u (tau z cs) = u cs

theorem update_tau {n : ℕ} (z : Pt ℤ) (cs : Fin n → Cell) (s : Fin n) (c : Cell) :
    Function.update (tau z cs) s (shiftC z c) = tau z (Function.update cs s c) := by
  funext r
  by_cases h : r = s
  · subst h; simp [tau]
  · simp [tau, Function.update_of_ne h]

/-! ## The operators -/

/-- The one-slot operator `T` in the slot `s`, centred at the base point of the slot `t`. -/
def lift {n : ℕ} (T : (Cell → ℝ) →ₗ[ℝ] (Cell → ℝ)) (s t : Fin n) : Ch n →ₗ[ℝ] Ch n where
  toFun u cs := T (fun c => u (Function.update cs s (shiftC (cs t).1 c))) (shiftC (-(cs t).1) (cs s))
  map_add' u v := by
    funext cs
    change T ((fun c => u _) + (fun c => v _)) _ = _
    rw [map_add]; rfl
  map_smul' a u := by
    funext cs
    change T (a • fun c => u _) _ = _
    rw [map_smul]; rfl

theorem lift_apply {n : ℕ} (T : (Cell → ℝ) →ₗ[ℝ] (Cell → ℝ)) (s t : Fin n) (u : Ch n)
    (cs : Fin n → Cell) : lift T s t u cs =
      T (fun c => u (Function.update cs s (shiftC (cs t).1 c))) (shiftC (-(cs t).1) (cs s)) := rfl

/-- The boundary in the slot `s`. -/
def bdS {n : ℕ} (s : Fin n) : Ch n →ₗ[ℝ] Ch n where
  toFun u cs := bd (fun c => u (Function.update cs s c)) (cs s)
  map_add' u v := by
    funext cs
    change bd ((fun c => u _) + (fun c => v _)) _ = _
    rw [map_add]; rfl
  map_smul' a u := by
    funext cs
    change bd (a • fun c => u _) _ = _
    rw [map_smul]; rfl

theorem bdS_apply {n : ℕ} (s : Fin n) (u : Ch n) (cs : Fin n → Cell) :
    bdS s u cs = bd (fun c => u (Function.update cs s c)) (cs s) := rfl

/-- The homotopy in the slot `s`, centred at the slot `t`. -/
def Qs {n : ℕ} (s t : Fin n) : Ch n →ₗ[ℝ] Ch n := lift Qh s t

/-- The sum over the position of the slot `0`, on its cubes of degree `0`. -/
def S1 {n : ℕ} : Ch (n + 1) →ₗ[ℝ] Ch n where
  toFun u cs := lsum (Pt ℤ) (fun x => u (Fin.cons (x, ∅) cs))
  map_add' u v := by funext cs; exact lsum_add_fun _ _
  map_smul' a u := by funext cs; exact lsum_mul_fun _ _

theorem S1_apply {n : ℕ} (u : Ch (n + 1)) (cs : Fin n → Cell) :
    S1 u cs = lsum (Pt ℤ) (fun x => u (Fin.cons (x, ∅) cs)) := rfl

/-- A chain of the slots `1, …, n` put at the base point of the last slot, in the slot `0`. -/
def ins {n : ℕ} : Ch (n + 1) →ₗ[ℝ] Ch (n + 2) where
  toFun v cs := if cs 0 = ((cs (Fin.last (n + 1))).1, ∅) then v (Fin.tail cs) else 0
  map_add' u v := by funext cs; simp only [Pi.add_apply]; split_ifs <;> ring
  map_smul' a u := by
    funext cs; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring

theorem ins_apply {n : ℕ} (v : Ch (n + 1)) (cs : Fin (n + 2) → Cell) :
    ins v cs = if cs 0 = ((cs (Fin.last (n + 1))).1, ∅) then v (Fin.tail cs) else 0 := rfl

/-! ## The boundary commutes with operators in other variables -/

theorem bd_comm_lin {ι : Type} (L : (ι → ℝ) →ₗ[ℝ] ℝ) (G : Cell → ι → ℝ) (c₀ : Cell) :
    bd (fun c => L (G c)) c₀ = L (fun i => bd (fun c => G c i) c₀) := by
  simp only [bd_apply, bdβ_apply]
  rw [show (fun i => ∑ β : Dir, if β ∈ c₀.2 then (0 : ℝ) else sgn β c₀.2 *
      (G (c₀.1 - unit β, insert β c₀.2) i - G (c₀.1, insert β c₀.2) i)) =
      ∑ β : Dir, (if β ∈ c₀.2 then 0 else sgn β c₀.2 •
        (G (c₀.1 - unit β, insert β c₀.2) - G (c₀.1, insert β c₀.2))) by
    funext i; simp only [Finset.sum_apply]; refine Finset.sum_congr rfl fun β _ => ?_
    split_ifs <;> simp]
  rw [map_sum]
  refine Finset.sum_congr rfl fun β _ => ?_
  split_ifs
  · simp
  · rw [map_smul, map_sub, smul_eq_mul]

theorem bd_shift (z : Pt ℤ) (g : Cell → ℝ) (c : Cell) :
    bd (fun c' => g (shiftC z c')) c = bd g (shiftC z c) := by
  simp only [bd_apply, bdβ_apply, shiftC]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [show c.1 - unit β + z = c.1 + z - unit β by abel]

theorem bdS_lift {n : ℕ} (T : (Cell → ℝ) →ₗ[ℝ] (Cell → ℝ)) {s t : Fin n} (hst : s ≠ t) (u : Ch n) :
    bdS s (lift T s t u) = lift (bd ∘ₗ T) s t u := by
  funext cs
  rw [bdS_apply, lift_apply, LinearMap.comp_apply]
  have hts : t ≠ s := Ne.symm hst
  simp only [lift_apply, Function.update_of_ne hts, Function.update_idem, Function.update_self]
  exact bd_shift _ _ _

theorem lift_bdS {n : ℕ} (T : (Cell → ℝ) →ₗ[ℝ] (Cell → ℝ)) (s t : Fin n) (u : Ch n) :
    lift T s t (bdS s u) = lift (T ∘ₗ bd) s t u := by
  funext cs
  rw [lift_apply, lift_apply, LinearMap.comp_apply]
  refine congrArg (fun g => T g _) (funext fun c => ?_)
  rw [bdS_apply]
  simp only [Function.update_idem, Function.update_self]
  rw [← bd_shift ((cs t).1)]

/-- Slices in the slot `s` are summable. -/
def SlSum {n : ℕ} (u : Ch n) (s : Fin n) : Prop := ∀ cs, Summable fun c => u (Function.update cs s c)

/-- **The homotopy identity in the slot `s`**, centred at the slot `t`. -/
theorem homotopyS {n : ℕ} {s t : Fin n} (hst : s ≠ t) {u : Ch n} (hu : SlSum u s) :
    bdS s (Qs s t u) + Qs s t (bdS s u) = u - lift (Pk 4) s t u := by
  funext cs
  simp only [Qs, Pi.add_apply, Pi.sub_apply]
  rw [bdS_lift _ hst, lift_bdS, lift_apply, lift_apply, LinearMap.comp_apply,
    LinearMap.comp_apply, ← Pi.add_apply (bd (Qh _)), homotopy, Pi.sub_apply, lift_apply]
  · simp [shiftC_shiftC_neg]
  · exact (hu cs).comp_injective (shiftC_injective _)

theorem bdS_lift_comm {n : ℕ} (T : (Cell → ℝ) →ₗ[ℝ] (Cell → ℝ)) {r s t : Fin n} (hrs : r ≠ s)
    (hrt : r ≠ t) (u : Ch n) : bdS r (lift T s t u) = lift T s t (bdS r u) := by
  funext cs
  rw [bdS_apply, lift_apply]
  simp only [lift_apply, Function.update_of_ne (Ne.symm hrt), Function.update_of_ne (Ne.symm hrs)]
  have key := bd_comm_lin (LinearMap.proj (shiftC (-(cs t).1) (cs s)) ∘ₗ T)
    (fun c c' => u (Function.update (Function.update cs r c) s (shiftC (cs t).1 c'))) (cs r)
  simp only [LinearMap.comp_apply, LinearMap.proj_apply] at key
  rw [key]
  refine congrArg (fun g => T g _) (funext fun c => ?_)
  rw [bdS_apply, Function.update_of_ne hrs]
  refine congrArg (fun g => bd g _) (funext fun c' => ?_)
  rw [Function.update_comm hrs]

theorem bdS_comm {n : ℕ} {r s : Fin n} (hrs : r ≠ s) (u : Ch n) : bdS r (bdS s u) = bdS s (bdS r u) := by
  funext cs
  rw [bdS_apply, bdS_apply]
  simp only [bdS_apply, Function.update_of_ne (Ne.symm hrs), Function.update_of_ne hrs]
  have key := bd_comm_lin (LinearMap.proj (cs s) ∘ₗ bd)
    (fun c c' => u (Function.update (Function.update cs r c) s c')) (cs r)
  simp only [LinearMap.comp_apply, LinearMap.proj_apply] at key
  rw [key]
  refine congrArg (fun g => bd g _) (funext fun c => ?_)
  refine congrArg (fun g => bd g _) (funext fun c' => ?_)
  rw [Function.update_comm hrs]

theorem S1_bdS {n : ℕ} (s : Fin n) (u : Ch (n + 1)) : S1 (bdS s.succ u) = bdS s (S1 u) := by
  funext cs
  rw [S1_apply, bdS_apply]
  simp only [S1_apply]
  have key := bd_comm_lin (lsum (Pt ℤ))
    (fun c x => u (Fin.cons (x, ∅) (Function.update cs s c))) (cs s)
  rw [key]
  refine congrArg (lsum (Pt ℤ)) (funext fun x => ?_)
  rw [bdS_apply, Fin.cons_succ]
  simp only [Fin.cons_update]

theorem S1_ins {n : ℕ} (v : Ch (n + 1)) : S1 (ins v) = v := by
  funext cs
  rw [S1_apply]
  have h : (fun x : Pt ℤ => ins v (Fin.cons (x, ∅) cs)) =
      fun x => if x = (cs (Fin.last n)).1 then v cs else 0 := by
    funext x
    rw [ins_apply]
    simp only [Fin.cons_zero, Fin.tail_cons]
    rw [show (Fin.last (n + 1) : Fin (n + 2)) = (Fin.last n).succ from rfl, Fin.cons_succ]
    simp only [Prod.mk.injEq, and_true]
  rw [h, lsum_eq]
  · exact tsum_ite_eq _ _
  · exact summable_of_ne_finset_zero (s := {(cs (Fin.last n)).1}) fun x hx => by
      rw [if_neg (by simpa using hx)]

theorem bdS_ins {n : ℕ} {s : Fin (n + 1)} (hs : s ≠ Fin.last n) (v : Ch (n + 1)) :
    bdS s.succ (ins v) = ins (bdS s v) := by
  funext cs
  have hs0 : s.succ ≠ 0 := Fin.succ_ne_zero s
  have hsl : s.succ ≠ Fin.last (n + 1) := fun h => hs (Fin.succ_injective _ h)
  rw [bdS_apply, ins_apply]
  simp only [ins_apply, Function.update_of_ne (Ne.symm hs0), Function.update_of_ne (Ne.symm hsl)]
  split_ifs with h
  · rw [bdS_apply]
    simp only [Fin.tail_update_succ]
    rfl
  · have : (fun _ : Cell => (0 : ℝ)) = 0 := rfl
    rw [this, map_zero]; rfl

/-! ## Translation invariance -/

theorem TI_lift {n : ℕ} (T : (Cell → ℝ) →ₗ[ℝ] (Cell → ℝ)) (s t : Fin n) {u : Ch n} (hu : TI u) :
    TI (lift T s t u) := by
  intro z cs
  rw [lift_apply, lift_apply]
  have h1 : (tau z cs t).1 = (cs t).1 + z := rfl
  have h2 : shiftC (-(tau z cs t).1) (tau z cs s) = shiftC (-(cs t).1) (cs s) := by
    simp [tau, shiftC]
  rw [h2]
  refine congrArg (fun g => T g _) (funext fun c => ?_)
  rw [h1, ← shiftC_shiftC, update_tau, hu]

theorem TI_bdS {n : ℕ} (s : Fin n) {u : Ch n} (hu : TI u) : TI (bdS s u) := by
  intro z cs
  rw [bdS_apply, bdS_apply]
  rw [show tau z cs s = shiftC z (cs s) from rfl, ← bd_shift]
  refine congrArg (fun g => bd g _) (funext fun c => ?_)
  rw [update_tau, hu]

theorem TI_ins {n : ℕ} {v : Ch (n + 1)} (hv : TI v) : TI (ins v) := by
  intro z cs
  rw [ins_apply, ins_apply]
  have h1 : Fin.tail (tau z cs) = tau z (Fin.tail cs) := rfl
  have h2 : (tau z cs 0 = ((tau z cs (Fin.last (n + 1))).1, ∅)) ↔
      (cs 0 = ((cs (Fin.last (n + 1))).1, ∅)) := by
    simp only [tau, shiftC, Prod.ext_iff, add_left_inj]
  by_cases h : cs 0 = ((cs (Fin.last (n + 1))).1, ∅)
  · rw [if_pos (h2.2 h), if_pos h, h1, hv]
  · rw [if_neg (fun h' => h (h2.1 h')), if_neg h]

theorem TI_S1 {n : ℕ} {u : Ch (n + 1)} (hu : TI u) (hs : SlSum u 0) : TI (S1 u) := by
  intro z cs
  rw [S1_apply, S1_apply]
  have hsum : ∀ cs' : Fin n → Cell, Summable fun x : Pt ℤ => u (Fin.cons (x, ∅) cs') := by
    intro cs'
    have := (hs (Fin.cons ((0 : Pt ℤ), ∅) cs')).comp_injective
      (i := fun x : Pt ℤ => ((x, ∅) : Cell)) fun x y h => congrArg Prod.fst h
    simpa [Fin.update_cons_zero, Function.comp_def] using this
  rw [lsum_eq (hsum _), lsum_eq (hsum _),
    ← (Equiv.subRight z).tsum_eq (fun x => u (Fin.cons (x, ∅) cs))]
  refine tsum_congr fun x => ?_
  rw [← hu z (Fin.cons (Equiv.subRight z x, ∅) cs)]
  congr 1
  funext r
  refine Fin.cases ?_ (fun r => ?_) r
  · simp [tau, shiftC]
  · simp [tau]

/-! ## Degrees -/

/-- The slot `s` of `u` has degree `d`. -/
def DegSupp {n : ℕ} (u : Ch n) (s : Fin n) (d : ℕ) : Prop := ∀ cs, u cs ≠ 0 → (cs s).2.card = d

theorem degSupp_sub {n : ℕ} {u v : Ch n} {s : Fin n} {d : ℕ} (hu : DegSupp u s d) (hv : DegSupp v s d) :
    DegSupp (u - v) s d := by
  intro cs h
  by_contra hc
  apply h
  rw [Pi.sub_apply, (not_not.1 (mt (hu cs) hc)), (not_not.1 (mt (hv cs) hc)), sub_zero]

theorem degSupp_zero {n : ℕ} (s : Fin n) (d : ℕ) : DegSupp (0 : Ch n) s d := fun _ h => absurd rfl h

theorem degSupp_lift_ne {n : ℕ} (T : (Cell → ℝ) →ₗ[ℝ] (Cell → ℝ)) {r s : Fin n} (hrs : r ≠ s) (t : Fin n)
    {u : Ch n} {d : ℕ} (hu : DegSupp u r d) : DegSupp (lift T s t u) r d := by
  intro cs h
  by_contra hc
  apply h
  rw [lift_apply]
  have : (fun c => u (Function.update cs s (shiftC (cs t).1 c))) = 0 := by
    funext c
    by_contra h'
    have := hu _ h'
    rw [Function.update_of_ne hrs] at this
    exact hc this
  rw [this, map_zero]; rfl

theorem degSupp_Qs {n : ℕ} {s : Fin n} (t : Fin n) {u : Ch n} {d : ℕ} (hu : DegSupp u s d) :
    DegSupp (Qs s t u) s (d + 1) := by
  intro cs h
  have hw : DegS (fun c => u (Function.update cs s (shiftC (cs t).1 c))) d := by
    intro c hc
    have := hu _ hc
    simpa [shiftC] using this
  have := degS_Qh hw _ h
  simpa [shiftC] using this

theorem degSupp_bdS_ne {n : ℕ} {r s : Fin n} (hrs : r ≠ s) {u : Ch n} {d : ℕ} (hu : DegSupp u r d) :
    DegSupp (bdS s u) r d := by
  intro cs h
  by_contra hc
  apply h
  rw [bdS_apply]
  have : (fun c => u (Function.update cs s c)) = 0 := by
    funext c
    by_contra h'
    have := hu _ h'
    rw [Function.update_of_ne hrs] at this
    exact hc this
  rw [this, map_zero]; rfl

theorem degSupp_bdS {n : ℕ} {s : Fin n} {u : Ch n} {d : ℕ} (hu : DegSupp u s (d + 1)) :
    DegSupp (bdS s u) s d := by
  intro cs h
  have hw : DegS (fun c => u (Function.update cs s c)) (d + 1) := by
    intro c hc
    have := hu _ hc
    simpa using this
  exact degS_bd hw _ h

theorem bdS_eq_zero_of_deg0 {n : ℕ} {s : Fin n} {u : Ch n} (hu : DegSupp u s 0) : bdS s u = 0 := by
  funext cs
  rw [bdS_apply]
  have hw : DegS (fun c => u (Function.update cs s c)) 0 := by
    intro c hc
    have := hu _ hc
    simpa using this
  rw [bd_eq_zero_of_degS_zero hw]; rfl

theorem lift_Pk4_eq_zero {n : ℕ} {s t : Fin n} {u : Ch n} {d : ℕ} (hd : 1 ≤ d) (hu : DegSupp u s d) :
    lift (Pk 4) s t u = 0 := by
  funext cs
  rw [lift_apply]
  have hz : CompZero (fun c => u (Function.update cs s (shiftC (cs t).1 c))) ∅ := by
    intro y
    by_contra h
    have := hu _ h
    simp [shiftC] at this
    omega
  rw [Pk4_eq_zero_of_compZero hz]; rfl

theorem degSupp_S1 {n : ℕ} {s : Fin n} {u : Ch (n + 1)} {d : ℕ} (hu : DegSupp u s.succ d) :
    DegSupp (S1 u) s d := by
  intro cs h
  by_contra hc
  apply h
  rw [S1_apply]
  have : (fun x : Pt ℤ => u (Fin.cons (x, ∅) cs)) = fun _ => 0 := by
    funext x
    by_contra h'
    have := hu _ h'
    rw [Fin.cons_succ] at this
    exact hc this
  rw [this, lsum_zero_fun]

theorem degSupp_ins {n : ℕ} {s : Fin (n + 1)} {v : Ch (n + 1)} {d : ℕ} (hv : DegSupp v s d) :
    DegSupp (ins v) s.succ d := by
  intro cs h
  rw [ins_apply] at h
  split_ifs at h
  · exact hv _ h
  · exact absurd rfl h

theorem degSupp_ins_zero {n : ℕ} (v : Ch (n + 1)) : DegSupp (ins v) 0 0 := by
  intro cs h
  rw [ins_apply] at h
  split_ifs at h with h1
  · rw [h1]; rfl
  · exact absurd rfl h

end YMFlow.M2.Proofs.Curls
