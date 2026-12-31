module

public import SigmaModel.Proofs.Cost.Tuples.Geometry

/-! Separated squares and their coverage, L5633–L5644. -/

public section

namespace SigmaModel.MobResponseLowerProof

abbrev PackingIndex (R s : ℕ) := Fin (R / (s + 1)) × Fin (R / (s + 1))

def packingCorner {R s : ℕ} (i : PackingIndex R s) : Site R R :=
  (((s + 1) * i.1.val : ℕ), ((s + 1) * i.2.val : ℕ))

private theorem offset_bound {R s : ℕ} (i : Fin (R / (s+1))) {a : ℕ} (ha : a < s) :
    (s+1)*i.val+a+1 < R := by
  have h := Nat.mul_le_mul_left (s+1) (Nat.succ_le_of_lt i.isLt)
  rw [Nat.mul_succ] at h
  have h' := Nat.mul_div_le R (s+1)
  omega

private theorem recover {s i a : ℕ} (ha : a < s) (b : ℕ) (hb : b ≤ 1) :
    ((s+1)*i+a+b)/(s+1) = i := by
  rw [Nat.add_assoc, Nat.mul_add_div (by omega : 0 < s+1),
    Nat.div_eq_of_lt (by omega : a+b < s+1), add_zero]

/-- No site or positive coordinate neighbour of one packed square lies in another. -/
theorem packing_separated {R s : ℕ} [NeZero R] :
    (∀ i j : PackingIndex R s, i ≠ j →
      Disjoint (square (packingCorner i) s) (square (packingCorner j) s)) ∧
    (∀ i j : PackingIndex R s, i ≠ j → ∀ x ∈ square (packingCorner i) s,
      ∀ k : Fin 2, x + step R R k ∉ square (packingCorner j) s) := by
  have sep (i j : PackingIndex R s) (x y : Site R R)
      (hx : x ∈ square (packingCorner i) s) (hy : y ∈ square (packingCorner j) s)
      (b c : ℕ) (hb : b ≤ 1) (hc : c ≤ 1)
      (he : x + ((b : ZMod R), (c : ZMod R)) = y) : i = j := by
    obtain ⟨u, hu, v, hv, rfl⟩ := CostTuples.mem_square_coords.mp hx
    obtain ⟨u', hu', v', hv', rfl⟩ := CostTuples.mem_square_coords.mp hy
    have h₁ := congrArg Prod.fst he
    have h₂ := congrArg Prod.snd he
    simp only [CostTuples.squareCorner, packingCorner, Prod.fst_add, Prod.snd_add] at h₁ h₂
    simp only [← Nat.cast_add] at h₁ h₂
    have h₁' := congrArg ZMod.val h₁
    have h₂' := congrArg ZMod.val h₂
    rw [ZMod.val_natCast_of_lt (by have := offset_bound i.1 hu; omega),
      ZMod.val_natCast_of_lt (by have := offset_bound j.1 hu'; omega)] at h₁'
    rw [ZMod.val_natCast_of_lt (by have := offset_bound i.2 hv; omega),
      ZMod.val_natCast_of_lt (by have := offset_bound j.2 hv'; omega)] at h₂'
    apply Prod.ext <;> apply Fin.ext
    · have h := congrArg (fun x : ℕ => x / (s+1)) h₁'
      change ((s+1)*i.1.val+u+b)/(s+1) = ((s+1)*j.1.val+u'+0)/(s+1) at h
      simpa only [recover hu b hb, recover hu' 0 (by omega)] using h
    · have h := congrArg (fun x : ℕ => x / (s+1)) h₂'
      change ((s+1)*i.2.val+v+c)/(s+1) = ((s+1)*j.2.val+v'+0)/(s+1) at h
      simpa only [recover hv c hc, recover hv' 0 (by omega)] using h
  constructor
  · intro i j hij
    apply Finset.disjoint_left.mpr
    intro x hx hy
    apply hij
    exact sep i j x x hx hy 0 0 (by omega) (by omega) (by simp)
  · intro i j hij x hx k hy
    apply hij
    fin_cases k
    · exact sep i j x _ hx hy 1 0 (by omega) (by omega) (by simp [step])
    · exact sep i j x _ hx hy 0 1 (by omega) (by omega) (by simp [step])

/-- The fraction of covered sites differs from one by the spacing and end losses. -/
theorem packing_fraction {R s : ℕ} (hs : 0 < s) (hR : s ≤ R) :
    let f := ((R / (s + 1) : ℕ) : ℝ)^2 * ((s : ℝ)/R)^2
    0 ≤ f ∧ f ≤ 1 ∧ 1 - f ≤ 2 / (s : ℝ) + 4 * (s : ℝ) / R := by
  dsimp only
  have hs' : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hR' : (0 : ℝ) < R := by exact_mod_cast (hs.trans_le hR)
  let m := R/(s+1)
  have hlo : (m : ℝ) * (s+1) ≤ R := by
    exact_mod_cast (show m*(s+1) ≤ R from Nat.div_mul_le_self _ _)
  have hhi : (R : ℝ) < (m+1)*(s+1) := by
    exact_mod_cast (show R < (m+1)*(s+1) from
      (Nat.div_lt_iff_lt_mul (by omega : 0 < s+1)).mp (by dsimp [m]; omega))
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have hx : 0 ≤ (m : ℝ)*s/R := by positivity
  have hx' : (m : ℝ)*s/R ≤ 1 := (div_le_one hR').mpr (by nlinarith)
  have hm' : (m : ℝ) ≤ R/s := (le_div_iff₀ (by positivity)).mpr (by nlinarith)
  have hgap : 1 - (m : ℝ)*s/R ≤ 1/s + 2*(s : ℝ)/R := by
    have h : (R : ℝ) - m*s ≤ R/s + 2*s := by nlinarith only [hhi, hm', hs']
    calc
      1 - (m : ℝ)*s/R = ((R : ℝ) - m*s)/R := by field_simp
      _ ≤ (R/s + 2*s)/R := div_le_div_of_nonneg_right h hR'.le
      _ = 1/s + 2*(s : ℝ)/R := by field_simp
  have hf : (m : ℝ)^2 * ((s : ℝ)/R)^2 = ((m : ℝ)*s/R)^2 := by ring
  change 0 ≤ (m : ℝ)^2 * ((s : ℝ)/R)^2 ∧
    (m : ℝ)^2 * ((s : ℝ)/R)^2 ≤ 1 ∧
    1 - (m : ℝ)^2 * ((s : ℝ)/R)^2 ≤ _
  rw [hf]
  refine ⟨sq_nonneg _, by nlinarith, ?_⟩
  calc
    1 - ((m : ℝ)*s/R)^2 ≤ 2*(1-(m : ℝ)*s/R) := by
      nlinarith only [sq_nonneg (1-(m : ℝ)*s/R)]
    _ ≤ 2*(1/s + 2*(s : ℝ)/R) := mul_le_mul_of_nonneg_left hgap (by norm_num)
    _ = _ := by ring

end SigmaModel.MobResponseLowerProof
