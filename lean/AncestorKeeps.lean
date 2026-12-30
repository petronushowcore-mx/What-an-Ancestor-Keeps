/-
Kernels of the paper "What an Ancestor Keeps".

The comments name the statements of the paper. Loads, charges, shares and capacities are elements
of an arbitrary linearly ordered field, assumed to be Archimedean where a line is shown to end. The bounds of Theorem 11(b),
Theorem 12(b) and (c) and Corollary 12.1 are inequalities over any such field.
Five places stand over a particular number system. They are the known case of Section 7 and the first case of
Theorem 10(c) over the reals, the second example without a shelter level and the stock that attains the count of
Theorem 9 over the rational numbers, and the second case of Theorem 10(c) in whole units.
A premise about a line that may end is asked only up to its last carrier or term. The equations of a `Line`
and the recursions of the least line in Theorems 11(c) and 12(c) are asked throughout, because they can be
continued beyond the last carrier.
-/
import Mathlib

open Finset

namespace AncestorKeeps

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-! ### Theorem 7 and Theorem 8. The accounts of a line -/

/-- Carrier `k` opens at `φ k`, is charged `w k` for service and `g k` for its heirs, passes `p k` and
keeps `l k`. Its successor is charged `b k` for taking over and brings back `r k`, the part of its own
account that is not in the passed part. A successor new to the line has `r k = 0`. A line that ends fits in
as well, because it can be continued by entries that charge nothing and pass everything. -/
structure Line (K : Type*) [Field K] where
  φ : ℕ → K
  w : ℕ → K
  g : ℕ → K
  p : ℕ → K
  l : ℕ → K
  b : ℕ → K
  r : ℕ → K
  divided : ∀ k, φ k + w k + g k = p k + l k
  opened : ∀ k, φ (k + 1) = p k + b k + r k

namespace Line

/-- The closing load of carrier `k`. -/
def closing (L : Line K) (k : ℕ) : K := L.φ k + L.w k + L.g k

/-- Everything laid on the line before carrier `n` serves. -/
def laid (L : Line K) (n : ℕ) : K := L.φ 0 + ∑ k ∈ range n, (L.w k + L.g k + L.b k)

/-- Everything that the carriers before `n` keep, less what was brought back. -/
def kept (L : Line K) (n : ℕ) : K := ∑ k ∈ range n, (L.l k - L.r k)

/-- Theorem 7(a). -/
theorem working_eq_laid_sub_kept (L : Line K) (n : ℕ) : L.φ n = L.laid n - L.kept n := by
  induction n with
  | zero => simp [laid, kept]
  | succ n ih =>
    have h₁ := L.divided n
    have h₂ := L.opened n
    simp only [laid, kept, sum_range_succ] at ih ⊢
    linear_combination h₂ - h₁ + ih

/-- Theorem 7(c). -/
theorem change_at_handover (L : Line K) (k : ℕ) :
    L.φ (k + 1) - L.closing k = L.b k + L.r k - L.l k := by
  have h₁ := L.divided k
  have h₂ := L.opened k
  simp only [closing]
  linear_combination h₂ - h₁

/-- Theorem 7(c), the last sentence. -/
theorem falls_iff (L : Line K) (k : ℕ) : L.φ (k + 1) < L.closing k ↔ L.b k + L.r k < L.l k := by
  have h := L.change_at_handover k
  constructor <;> intro h' <;> linarith

/-- Theorem 7(d). A bearer that takes over from itself brings back all that it kept. -/
theorem same_bearer (L : Line K) (k : ℕ) (h : L.r k = L.l k) : L.φ (k + 1) = L.closing k + L.b k := by
  have h₁ := L.change_at_handover k
  rw [h] at h₁
  linarith

/-- Theorem 7(e), the first claim. The carrier that works now need not have closed. -/
theorem kept_ge (L : Line K) {C : K} (n : ℕ) (hC : L.φ n ≤ C) : L.laid n - C ≤ L.kept n := by
  have h := L.working_eq_laid_sub_kept n
  linarith

/-- Theorem 7(e), the second claim. -/
theorem kept_ge_floor (L : Line K) {C δ : K} (n : ℕ) (hC : L.φ n ≤ C)
    (hδ : ∀ k < n, δ ≤ L.w k + L.g k + L.b k) :
    L.φ 0 + n * δ - C ≤ L.kept n := by
  have h := L.kept_ge n hC
  have hs : (n : K) * δ ≤ ∑ k ∈ range n, (L.w k + L.g k + L.b k) := by
    have := card_nsmul_le_sum (range n) (fun k => L.w k + L.g k + L.b k) δ
      (fun k hk => hδ k (mem_range.mp hk))
    simpa [nsmul_eq_mul] using this
  simp only [laid] at h
  linarith

/-- Theorem 8. The holding of carriers `0, …, n` when a unit of holding costs a unit of load. -/
theorem holding (L : Line K) (n : ℕ) :
    ∑ k ∈ range (n + 1), L.w k
      = (L.closing n - L.φ 0 - L.g n) + ∑ k ∈ range n, (L.l k - L.r k - L.g k - L.b k) := by
  induction n with
  | zero =>
    simp only [closing, zero_add, range_one, range_zero, sum_singleton, sum_empty]
    ring
  | succ n ih =>
    have h₁ := L.divided n
    have h₂ := L.opened n
    rw [sum_range_succ, ih, sum_range_succ]
    simp only [closing] at *
    linear_combination -h₂ + h₁

/-- Theorem 8, the last sentence. Carrier `k` holds `y k` and is charged at least `δ` times this for its service. -/
theorem holding_rate (L : Line K) {δ : K} (hδ : 0 < δ) (y : ℕ → K) (n : ℕ)
    (cost : ∀ k ≤ n, y k * δ ≤ L.w k) :
    ∑ k ∈ range (n + 1), y k
      ≤ ((L.closing n - L.φ 0 - L.g n) + ∑ k ∈ range n, (L.l k - L.r k - L.g k - L.b k)) / δ := by
  rw [le_div_iff₀ hδ, ← L.holding n, sum_mul]
  exact sum_le_sum fun k hk => cost k (Nat.lt_succ_iff.mp (mem_range.mp hk))

end Line

/-! ### Theorem 9. A finite stock ends -/

/-- `N` terms are served. `A t x` is the account of bearer `x` before term `t`, and `β t` is the bearer who
serves it. Nothing is asked of what comes after the last term. -/
theorem terms_of_bearer {B : Type*} [DecidableEq B] (A : ℕ → B → K) (β : ℕ → B) (C : B → K) {δ : K} (N : ℕ)
    (never_falls : ∀ t < N, ∀ x, A t x ≤ A (t + 1) x)
    (charged : ∀ t < N, A t (β t) + δ ≤ A (t + 1) (β t))
    (within : ∀ t ≤ N, ∀ x, A t x ≤ C x) (x : B) :
    (((range N).filter (fun t => β t = x)).card : K) * δ ≤ C x - A 0 x := by
  have key : ∀ m ≤ N, A 0 x + (((range m).filter (fun t => β t = x)).card : K) * δ ≤ A m x := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      have hm' : m < N := Nat.lt_of_succ_le hm
      have before := ih hm'.le
      rw [range_add_one, filter_insert]
      by_cases h : β m = x
      · rw [ite_eq_left h, card_insert_of_notMem (by simp)]
        have := charged m hm'
        rw [h] at this
        push_cast
        linarith
      · rw [ite_eq_right h]
        exact before.trans (never_falls m hm' x)
  have h₁ := key N le_rfl
  have h₂ := within N le_rfl x
  linarith

/-- Theorem 9. Every bearer gives a whole number of terms. -/
theorem finite_stock_floor [FloorSemiring K] {B : Type*} [Fintype B] [DecidableEq B] (A : ℕ → B → K)
    (β : ℕ → B) (C : B → K) {δ : K} (hδ : 0 < δ) (N : ℕ)
    (never_falls : ∀ t < N, ∀ x, A t x ≤ A (t + 1) x)
    (charged : ∀ t < N, A t (β t) + δ ≤ A (t + 1) (β t))
    (within : ∀ t ≤ N, ∀ x, A t x ≤ C x) : N ≤ ∑ x, ⌊(C x - A 0 x) / δ⌋₊ := by
  have hN : N = ∑ x : B, ((range N).filter (fun t => β t = x)).card := by
    have := card_eq_sum_card_fiberwise (s := range N) (t := univ) (f := β) (fun _ _ => mem_univ _)
    rwa [card_range] at this
  calc N = ∑ x : B, ((range N).filter (fun t => β t = x)).card := hN
    _ ≤ ∑ x, ⌊(C x - A 0 x) / δ⌋₊ := sum_le_sum fun x _ => by
        apply Nat.le_floor
        rw [le_div_iff₀ hδ]
        exact terms_of_bearer A β C N never_falls charged within x

/-- The premises of the count can be met, and the count is attained. One bearer of capacity `N` gives `N`
terms at a floor of one. -/
theorem finite_stock_attained (N : ℕ) : ∃ (A : ℕ → Unit → ℚ) (β : ℕ → Unit) (C : Unit → ℚ),
    (∀ t < N, ∀ x, A t x ≤ A (t + 1) x) ∧ (∀ t < N, A t (β t) + 1 ≤ A (t + 1) (β t)) ∧
      (∀ t ≤ N, ∀ x, A t x ≤ C x) ∧ N = ∑ x, ⌊(C x - A 0 x) / 1⌋₊ := by
  refine ⟨fun t _ => (t : ℚ), fun _ => (), fun _ => (N : ℚ), ?_, ?_, ?_, ?_⟩
  · intro t _ _
    push_cast
    linarith
  · intro t _
    push_cast
    exact le_rfl
  · intro t ht _
    exact Nat.cast_le.mpr ht
  · simp

/-- The same count without floors, which is weaker and serves the last sentence. -/
theorem finite_stock {B : Type*} [Fintype B] [DecidableEq B] (A : ℕ → B → K) (β : ℕ → B) (C : B → K)
    {δ : K} (N : ℕ) (never_falls : ∀ t < N, ∀ x, A t x ≤ A (t + 1) x)
    (charged : ∀ t < N, A t (β t) + δ ≤ A (t + 1) (β t))
    (within : ∀ t ≤ N, ∀ x, A t x ≤ C x) : (N : K) * δ ≤ ∑ x, (C x - A 0 x) := by
  have hN : (N : K) = ∑ x : B, (((range N).filter (fun t => β t = x)).card : K) := by
    have := card_eq_sum_card_fiberwise (s := range N) (t := univ) (f := β) (fun _ _ => mem_univ _)
    rw [card_range] at this
    exact_mod_cast this
  rw [hN, sum_mul]
  exact sum_le_sum fun x _ => terms_of_bearer A β C N never_falls charged within x

/-- Theorem 9, the last sentence. A finite stock has no endless line of service. -/
theorem finite_stock_no_endless [Archimedean K] {B : Type*} [Fintype B] [DecidableEq B]
    (A : ℕ → B → K) (β : ℕ → B) (C : B → K) {δ : K} (hδ : 0 < δ)
    (never_falls : ∀ t x, A t x ≤ A (t + 1) x)
    (charged : ∀ t, A t (β t) + δ ≤ A (t + 1) (β t))
    (within : ∀ t x, A t x ≤ C x) : False := by
  obtain ⟨N, hN⟩ := exists_nat_gt ((∑ x, (C x - A 0 x)) / δ)
  have := finite_stock A β C N (fun t _ => never_falls t) (fun t _ => charged t) (fun t _ => within t)
  rw [div_lt_iff₀ hδ] at hN
  linarith

/-! ### Theorem 10. The shelter level -/

/-- Openings of the least line. -/
def leastOpening (E p : K → K) (b φ₀ : K) : ℕ → K
  | 0 => φ₀
  | k + 1 => p (E (leastOpening E p b φ₀ k)) + b

/-- Theorem 10(a). The least line stays within capacity as long as any line does. The other line has the
carriers `0, …, n`, and an endless one is met by every `n`. -/
theorem least_line_least {E p : K → K} (hE : Monotone E) (hp : Monotone p) {b φ₀ C : K}
    (φ e : ℕ → K) (n : ℕ) (h₀ : φ 0 = φ₀) (hφ : ∀ k < n, φ (k + 1) = p (e k) + b)
    (he : ∀ k ≤ n, E (φ k) ≤ e k) (hC : ∀ k ≤ n, e k ≤ C) :
    ∀ k ≤ n, E (leastOpening E p b φ₀ k) ≤ C := by
  have key : ∀ k ≤ n, leastOpening E p b φ₀ k ≤ φ k := by
    intro k
    induction k with
    | zero => intro _; simp [leastOpening, h₀]
    | succ k ih =>
      intro hk
      have hk' : k < n := Nat.lt_of_succ_le hk
      have h : E (leastOpening E p b φ₀ k) ≤ e k := (hE (ih hk'.le)).trans (he k hk'.le)
      have := hp h
      rw [hφ k hk', leastOpening]
      linarith
  exact fun k hk => (hE (key k hk)).trans ((he k hk).trans (hC k hk))

/-- Theorem 10(b). A shelter level keeps the least line within capacity for ever. -/
theorem shelter_suffices {E p : K → K} (hE : Monotone E) (hp : Monotone p) {b φ₀ s C : K}
    (h₀ : φ₀ ≤ s) (hs : E s ≤ C) (hF : p (E s) + b ≤ s) (k : ℕ) : E (leastOpening E p b φ₀ k) ≤ C := by
  have key : ∀ k, leastOpening E p b φ₀ k ≤ s := by
    intro k
    induction k with
    | zero => simpa [leastOpening] using h₀
    | succ k ih =>
      have := hp (hE ih)
      rw [leastOpening]
      linarith
  exact (hE (key k)).trans hs

/-- Openings of the least line in whole units. -/
def leastOpeningNat (E p : ℕ → ℕ) (b φ₀ : ℕ) : ℕ → ℕ
  | 0 => φ₀
  | k + 1 => p (E (leastOpeningNat E p b φ₀ k)) + b

/-- Theorem 10(c) in whole units. An endless least line has a shelter level. -/
theorem shelter_exists_nat (E p : ℕ → ℕ) (b φ₀ C : ℕ) (hE : ∀ n, n ≤ E n)
    (hC : ∀ k, E (leastOpeningNat E p b φ₀ k) ≤ C) :
    ∃ s, φ₀ ≤ s ∧ E s ≤ C ∧ p (E s) + b ≤ s := by
  set f := leastOpeningNat E p b φ₀ with hf
  have bounded : ∀ k, f k ≤ C := fun k => (hE _).trans (hC k)
  have stops : ∃ k, f (k + 1) ≤ f k := by
    by_contra h
    push Not at h
    have grows : ∀ k, k ≤ f k := by
      intro k
      induction k with
      | zero => exact Nat.zero_le _
      | succ k ih => exact Nat.succ_le_of_lt (lt_of_le_of_lt ih (h k))
    have := grows (C + 1)
    have := bounded (C + 1)
    omega
  classical
  let k := Nat.find stops
  have hk : f (k + 1) ≤ f k := Nat.find_spec stops
  have rises : ∀ j, j ≤ k → f 0 ≤ f j := by
    intro j
    induction j with
    | zero => intro _; exact le_rfl
    | succ j ih =>
      intro hj
      have : ¬ f (j + 1) ≤ f j := Nat.find_min stops (Nat.lt_of_succ_le hj)
      exact (ih (Nat.le_of_succ_le hj)).trans (not_le.mp this).le
  exact ⟨f k, rises k le_rfl, hC k, hk⟩

/-- Theorem 10(c) over the real numbers. With rules that are continuous from the left, an endless least line has a
shelter level. Where no service fits, `E` stands at some load above `C`, and it has to be continuous there too. -/
theorem shelter_exists_real {E p : ℝ → ℝ} (hE : Monotone E) (hp : Monotone p) {b φ₀ C : ℝ}
    (hle : ∀ x, x ≤ E x) (cE : ∀ x, ContinuousWithinAt E (Set.Iic x) x)
    (cp : ∀ x, ContinuousWithinAt p (Set.Iic x) x)
    (hC : ∀ k, E (leastOpening E p b φ₀ k) ≤ C) :
    ∃ s, φ₀ ≤ s ∧ E s ≤ C ∧ p (E s) + b ≤ s := by
  set f := leastOpening E p b φ₀ with hf
  have step : ∀ k, f (k + 1) = p (E (f k)) + b := fun _ => rfl
  by_cases h : f 1 ≤ f 0
  · exact ⟨φ₀, le_rfl, hC 0, h⟩
  · have rises : Monotone f := by
      apply monotone_nat_of_le_succ
      intro k
      induction k with
      | zero => exact (not_le.mp h).le
      | succ k ih =>
        have := hp (hE ih)
        rw [step k, step (k + 1)]
        linarith
    have bounded : BddAbove (Set.range f) := ⟨C, by rintro _ ⟨k, rfl⟩; exact (hle _).trans (hC k)⟩
    have lim := tendsto_atTop_ciSup rises bounded
    have below : ∀ k, f k ≤ ⨆ k, f k := fun k => le_ciSup bounded k
    generalize (⨆ k, f k) = s at lim below
    have limE : Filter.Tendsto (fun k => E (f k)) Filter.atTop (nhds (E s)) :=
      (cE s).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨lim, Filter.Eventually.of_forall below⟩)
    have limP : Filter.Tendsto (fun k => p (E (f k)) + b) Filter.atTop (nhds (p (E s) + b)) :=
      ((cp (E s)).tendsto.comp
        (tendsto_nhdsWithin_iff.mpr ⟨limE, Filter.Eventually.of_forall fun k => hE (below k)⟩)).add_const b
    have limS : Filter.Tendsto (fun k => f (k + 1)) Filter.atTop (nhds s) :=
      (Filter.tendsto_add_atTop_iff_nat 1).mpr lim
    exact ⟨s, below 0, le_of_tendsto' limE hC, (tendsto_nhds_unique limP limS).le⟩

/-- The passing rule of the first example in Theorem 10(c). It jumps at the full load `2`. -/
def jump (e : K) : K := if e < 2 then e / 2 else 2

/-- Theorem 10(c), the last sentence. The least line of the first example is endless. -/
theorem jump_endless (k : ℕ) : leastOpening (fun x => x + 1) jump 0 0 k = 1 - (1 / 2 : K) ^ k := by
  induction k with
  | zero => simp [leastOpening]
  | succ k ih =>
    have h : (0 : K) < (1 / 2) ^ k := by positivity
    rw [leastOpening, ih, jump, ite_eq_left (by linarith), pow_succ]
    ring

/-- Theorem 10(c), the last sentence. The first example has no shelter level. -/
theorem jump_no_shelter : ¬ ∃ s : K, 0 ≤ s ∧ s + 1 ≤ 2 ∧ jump (s + 1) + 0 ≤ s := by
  rintro ⟨s, _, h₁, h₂⟩
  unfold jump at h₂
  split_ifs at h₂ with h <;> linarith

/-- The closing rule of the second example in Theorem 10(c), for loads from zero on. Above the root of two no service
fits within the capacity `2`, and a load of `3` or more stands for that. -/
def underRoot (x : ℚ) : ℚ := if x * x < 2 then (2 * x + 2) / (x + 2) else max 3 x

theorem no_rational_root (x : ℚ) : x * x ≠ 2 := by
  intro h
  have square : (x : ℝ) ^ 2 = 2 := by
    have := congrArg (fun y : ℚ => (y : ℝ)) h
    push_cast at this
    linarith [sq (x : ℝ)]
  have root : |(x : ℝ)| = Real.sqrt 2 := by rw [← square, Real.sqrt_sq_eq_abs]
  exact (root ▸ irrational_sqrt_two : Irrational |(x : ℝ)|) ⟨|x|, by push_cast; rfl⟩

/-- Theorem 10(c), the last sentence. In the second example no carrier closes below its opening load. -/
theorem le_underRoot {x : ℚ} (hx : 0 ≤ x) : x ≤ underRoot x := by
  unfold underRoot
  split_ifs with h
  · rw [le_div_iff₀ (by linarith)]; nlinarith
  · exact le_max_right 3 x

/-- Theorem 10(c), the last sentence. The rule of the second example never falls. -/
theorem underRoot_monotone : MonotoneOn underRoot (Set.Ici 0) := by
  intro x hx y hy hxy
  have hx : 0 ≤ x := hx
  have hy : 0 ≤ y := hy
  have low : (2 * x + 2) / (x + 2) ≤ 3 := by rw [div_le_iff₀ (by linarith)]; linarith
  unfold underRoot
  split_ifs with h₁ h₂ h₂
  · rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
  · exact low.trans (le_max_left 3 y)
  · exact absurd (lt_of_le_of_lt (mul_le_mul hxy hxy hx hy) h₂) h₁
  · exact max_le_max le_rfl hxy

/-- Theorem 10(c), the last sentence. The rule of the second example is continuous at every load. -/
theorem underRoot_continuous {x : ℚ} (hx : 0 ≤ x) : ContinuousAt underRoot x := by
  have square : Continuous fun y : ℚ => y * y := continuous_id.mul continuous_id
  rcases lt_or_gt_of_ne (no_rational_root x) with h | h
  · have near : ∀ᶠ y in nhds x, underRoot y = (2 * y + 2) / (y + 2) :=
      Filter.eventually_of_mem ((isOpen_lt square continuous_const).mem_nhds h) fun y hy => by
        unfold underRoot; exact ite_eq_left hy
    refine ContinuousAt.congr ?_ (near.mono fun _ e => e.symm)
    exact ContinuousAt.div (by fun_prop) (by fun_prop) (by linarith)
  · have near : ∀ᶠ y in nhds x, underRoot y = max 3 y :=
      Filter.eventually_of_mem ((isOpen_lt continuous_const square).mem_nhds h) fun y hy => by
        unfold underRoot; exact ite_eq_right (not_lt.mpr (le_of_lt hy))
    exact (continuous_const.max continuous_id).continuousAt.congr (near.mono fun _ e => e.symm)

/-- Theorem 10(c), the last sentence. The least line of the second example is endless. -/
theorem underRoot_endless (k : ℕ) : underRoot (leastOpening underRoot id 0 0 k) ≤ 2 := by
  have key : ∀ k, 0 ≤ leastOpening underRoot id 0 0 k ∧
      leastOpening underRoot id 0 0 k * leastOpening underRoot id 0 0 k < 2 := by
    intro k
    induction k with
    | zero => simp [leastOpening]
    | succ k ih =>
      obtain ⟨h₀, h⟩ := ih
      rw [leastOpening]
      generalize leastOpening underRoot id 0 0 k = x at h₀ h
      have pos : 0 < x + 2 := by linarith
      simp only [underRoot, ite_eq_left h, id, add_zero]
      refine ⟨by positivity, ?_⟩
      rw [div_mul_div_comm, div_lt_iff₀ (by positivity)]
      nlinarith
  obtain ⟨h₀, h⟩ := key k
  generalize leastOpening underRoot id 0 0 k = x at h₀ h
  rw [underRoot, ite_eq_left h, div_le_iff₀ (by linarith)]
  linarith

/-- Theorem 10(c), the last sentence. The second example has no shelter level. -/
theorem underRoot_no_shelter : ¬ ∃ s : ℚ, 0 ≤ s ∧ underRoot s ≤ 2 ∧ id (underRoot s) + 0 ≤ s := by
  rintro ⟨s, h₀, h₁, h₂⟩
  simp only [id, add_zero] at h₂
  unfold underRoot at h₁ h₂
  split_ifs at h₁ h₂ with h
  · rw [div_le_iff₀ (by linarith)] at h₂
    nlinarith
  · linarith [le_max_left 3 s]

/-- The step behind Theorem 10(d). Whether some closing load strands a successor is decided at the full load. -/
theorem no_dead_end_iff {E p : K → K} (hE : Monotone E) (hp : Monotone p) {b C : K} :
    (∀ e ≤ C, E (p e + b) ≤ C) ↔ E (p C + b) ≤ C := by
  constructor
  · intro h
    exact h C le_rfl
  · intro h e he
    exact (hE (by have := hp he; linarith)).trans h

/-- Theorem 10(d), for the lines that start at `φ₀`. -/
theorem never_stuck_iff {E p : K → K} (hE : Monotone E) (hp : Monotone p) {b φ₀ C : K} (h₀ : E φ₀ ≤ C) :
    (∀ (φ e : ℕ → K) (n : ℕ), φ 0 = φ₀ → (∀ k < n, φ (k + 1) = p (e k) + b) →
      (∀ k ≤ n, E (φ k) ≤ e k ∧ e k ≤ C) → E (p (e n) + b) ≤ C) ↔ E (p C + b) ≤ C := by
  constructor
  · intro h
    exact h (fun _ => φ₀) (fun _ => C) 0 rfl (fun k hk => absurd hk (Nat.not_lt_zero k)) (fun _ _ => ⟨h₀, le_rfl⟩)
  · intro h φ e n _ _ he
    exact (no_dead_end_iff hE hp).mpr h (e n) (he n le_rfl).2

/-! ### Theorem 11. The boundary for a constant share -/

/-- Theorem 11(a). Below the boundary every carrier leaves a successor that can close within capacity. -/
theorem share_continues {a c C e : K} (ha : 0 ≤ a) (h : c ≤ (1 - a) * C) (he : e ≤ C) :
    a * e + c ≤ C := by
  have := mul_le_mul_of_nonneg_left he ha
  linarith

/-- Theorem 11(b), the inequality behind the count. Above the boundary the excess bounds the number of carriers where the field is
Archimedean. -/
theorem share_bound {a c C : K} (ha : a ≤ 1) (e : ℕ → K) (n : ℕ)
    (step : ∀ k < n, a * e k + c ≤ e (k + 1)) (hC : ∀ k ≤ n, e k ≤ C) :
    (n : K) * (c - (1 - a) * C) ≤ C - e 0 := by
  have key : ∀ m ≤ n, e 0 + (m : K) * (c - (1 - a) * C) ≤ e m := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      have h₁ := ih (Nat.le_of_succ_le hm)
      have h₂ := step m (Nat.lt_of_succ_le hm)
      have h₃ := mul_le_mul_of_nonneg_left (hC m (Nat.le_of_succ_le hm)) (sub_nonneg.mpr ha)
      push_cast
      linarith
  have := key n le_rfl
  have := hC n le_rfl
  linarith

/-- Theorem 11, both directions at once. -/
theorem endless_iff [Archimedean K] {a c C e₀ : K} (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1) (h₀ : e₀ ≤ C) :
    (∃ e : ℕ → K, e 0 = e₀ ∧ (∀ k, e k ≤ C) ∧ ∀ k, a * e k + c ≤ e (k + 1)) ↔ c ≤ (1 - a) * C := by
  constructor
  · rintro ⟨e, he₀, hC, step⟩
    by_contra h
    push Not at h
    have hε : 0 < c - (1 - a) * C := sub_pos.mpr h
    obtain ⟨n, hn⟩ := exists_nat_gt ((C - e₀) / (c - (1 - a) * C))
    have := share_bound ha₁ e n (fun k _ => step k) (fun k _ => hC k)
    rw [div_lt_iff₀ hε] at hn
    rw [he₀] at this
    linarith
  · intro h
    refine ⟨fun k => Nat.rec e₀ (fun _ e => a * e + c) k, rfl, ?_, fun k => le_rfl⟩
    intro k
    induction k with
    | zero => exact h₀
    | succ k ih => exact share_continues ha₀ h ih

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- Theorem 11(c), the closed form of the least line for a share different from one. -/
theorem least_line_closed_form {a c : K} (ha : a ≠ 1) (e : ℕ → K)
    (step : ∀ k, e (k + 1) = a * e k + c) (k : ℕ) :
    e k = c / (1 - a) + a ^ k * (e 0 - c / (1 - a)) := by
  have h : (1 : K) - a ≠ 0 := sub_ne_zero.mpr (Ne.symm ha)
  induction k with
  | zero => simp
  | succ k ih =>
    rw [step, ih, pow_succ]
    field_simp
    ring

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- Theorem 11(c), the least line when everything is passed. -/
theorem least_line_whole {c : K} (e : ℕ → K) (step : ∀ k, e (k + 1) = e k + c) (k : ℕ) :
    e k = e 0 + k * c := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [step, ih]
    push_cast
    ring

/-- Theorem 11(c), the last sentence. If some line has a carrier `n`, the least line `l` has one as well. -/
theorem least_line_longest {a c C : K} (ha : 0 ≤ a) (e l : ℕ → K) (n : ℕ) (h₀ : l 0 ≤ e 0)
    (least : ∀ k, l (k + 1) = a * l k + c) (step : ∀ k < n, a * e k + c ≤ e (k + 1)) (hC : e n ≤ C) :
    l n ≤ C := by
  have key : ∀ k ≤ n, l k ≤ e k := by
    intro k
    induction k with
    | zero => intro _; exact h₀
    | succ k ih =>
      intro hk
      have h₁ := mul_le_mul_of_nonneg_left (ih (Nat.le_of_succ_le hk)) ha
      have h₂ := step k (Nat.lt_of_succ_le hk)
      rw [least]
      linarith
  exact (key n le_rfl).trans hC

/-- The largest value behind the known threshold of cell division in Section 7. -/
theorem division_threshold {a s : K} (ha₀ : 0 < a) (ha₁ : a < 1) :
    (1 - s) ^ 2 - (1 - s / a) ^ 2 ≤ (1 - a) / (1 + a) := by
  have h₁ : (0 : K) < 1 + a := by linarith
  have h₂ : (0 : K) < 1 - a := by linarith
  have key : (1 - a) / (1 + a) - ((1 - s) ^ 2 - (1 - s / a) ^ 2)
      = (1 - a) * (1 + a) / a ^ 2 * (s - a / (1 + a)) ^ 2 := by
    field_simp
    ring
  have : 0 ≤ (1 - a) * (1 + a) / a ^ 2 * (s - a / (1 + a)) ^ 2 := by positivity
  linarith

/-- The value is attained at the level `a / (1 + a)`. -/
theorem division_threshold_attained {a : K} (ha₀ : 0 < a) :
    (1 - a / (1 + a)) ^ 2 - (1 - a / (1 + a) / a) ^ 2 = (1 - a) / (1 + a) := by
  have h₁ : (0 : K) < 1 + a := by linarith
  field_simp
  ring

/-- The known case of Section 7. A shelter level exists exactly up to the threshold. A cell opened with
damage `s` closes at `1 - √((1 - s)² - 2 x)`, and the followed daughter receives the share `a`. -/
theorem known_threshold {a x : ℝ} (ha₀ : 0 < a) (ha₁ : a < 1) :
    (∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ 2 * x ≤ (1 - s) ^ 2 ∧ a * (1 - Real.sqrt ((1 - s) ^ 2 - 2 * x)) ≤ s) ↔
      2 * x ≤ (1 - a) / (1 + a) := by
  have hp : (0 : ℝ) < 1 + a := by linarith
  constructor
  · rintro ⟨s, _, hs₁, hin, hsh⟩
    have hr₀ : 0 ≤ Real.sqrt ((1 - s) ^ 2 - 2 * x) := Real.sqrt_nonneg _
    have hr₂ : Real.sqrt ((1 - s) ^ 2 - 2 * x) ^ 2 = (1 - s) ^ 2 - 2 * x := Real.sq_sqrt (by linarith)
    generalize Real.sqrt ((1 - s) ^ 2 - 2 * x) = r at hsh hr₀ hr₂
    by_cases hsa : s ≤ a
    · have h₁ : 1 - r ≤ s / a := by
        rw [le_div_iff₀ ha₀]
        linarith
      have h₂ : s / a ≤ 1 := by
        rw [div_le_one ha₀]
        exact hsa
      have h₃ : (1 - s / a) ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
      have h₄ := division_threshold (K := ℝ) (s := s) ha₀ ha₁
      linarith
    · push Not at hsa
      have h₁ : (1 - s) ^ 2 ≤ (1 - a) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
      have h₂ : (1 - a) ^ 2 ≤ (1 - a) / (1 + a) := by
        rw [le_div_iff₀ hp]
        nlinarith [mul_nonneg (sub_pos.mpr ha₁).le (sq_nonneg a)]
      linarith
  · intro h
    have top := division_threshold_attained (K := ℝ) ha₀
    have h₅ : 1 - a / (1 + a) / a ≤ Real.sqrt ((1 - a / (1 + a)) ^ 2 - 2 * x) :=
      Real.le_sqrt_of_sq_le (by linarith)
    refine ⟨a / (1 + a), by positivity, ?_, ?_, ?_⟩
    · rw [div_le_one hp]
      linarith
    · nlinarith [sq_nonneg (1 - a / (1 + a) / a)]
    · have h₆ := mul_le_mul_of_nonneg_left h₅ ha₀.le
      have h₇ : a * (a / (1 + a) / a) = a / (1 + a) := by field_simp
      nlinarith

/-! ### Theorem 12. Several kinds of load -/

/-- Theorem 12(b), the inequality behind the count. A kind that passes whole and is charged with a floor in every generation ends the
line where the field is Archimedean. -/
theorem whole_bound {β C : K} (e : ℕ → K) (n : ℕ) (step : ∀ k < n, e k + β ≤ e (k + 1))
    (hC : ∀ k ≤ n, e k ≤ C) : (n : K) * β ≤ C - e 0 := by
  have := share_bound (a := 1) (c := β) (C := C) le_rfl e n (by simpa using step) hC
  simpa using this

/-- Corollary 12.1. The Unit closes on carrier `k` with the burden `u k` and opens there with `o k`. The change to
carrier `k + 1` lays `x k` on it and the term of this carrier `y k`, and nothing is taken from it. -/
theorem unit_burden_bound {β C : K} (o u x y : ℕ → K) (n : ℕ) (opens : ∀ k < n, u k + x k ≤ o (k + 1))
    (serves : ∀ k < n, o (k + 1) + y k ≤ u (k + 1)) (charged : ∀ k < n, β ≤ x k + y k) (hC : ∀ k ≤ n, u k ≤ C) :
    (n : K) * β ≤ C - u 0 :=
  whole_bound u n (fun k hk => by linarith [opens k hk, serves k hk, charged k hk]) hC

/-- Theorem 12(c), the first claim. -/
theorem weighted_bound {ι : Type*} [Fintype ι] (A : ι → ι → K) (v c C : ι → K) (z : ℕ → ι → K)
    (hv : ∀ i, 0 ≤ v i) (hA : ∀ j, v j ≤ ∑ i, v i * A i j) (n : ℕ) (hz : ∀ k < n, ∀ i, 0 ≤ z k i)
    (step : ∀ k < n, ∀ i, (∑ j, A i j * z k j) + c i ≤ z (k + 1) i)
    (hC : ∀ k ≤ n, ∀ i, z k i ≤ C i) :
    (n : K) * ∑ i, v i * c i ≤ (∑ i, v i * C i) - ∑ i, v i * z 0 i := by
  have grow : ∀ k < n, (∑ i, v i * z k i) + ∑ i, v i * c i ≤ ∑ i, v i * z (k + 1) i := by
    intro k hk
    have h₁ : ∑ i, v i * ((∑ j, A i j * z k j) + c i) ≤ ∑ i, v i * z (k + 1) i :=
      sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (step k hk i) (hv i)
    have h₂ : ∑ i, v i * ((∑ j, A i j * z k j) + c i)
        = (∑ j, (∑ i, v i * A i j) * z k j) + ∑ i, v i * c i := by
      simp only [mul_add, sum_add_distrib, mul_sum, sum_mul]
      congr 1
      rw [sum_comm]
      exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by ring
    have h₃ : ∑ j, v j * z k j ≤ ∑ j, (∑ i, v i * A i j) * z k j :=
      sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hA j) (hz k hk j)
    linarith
  have top : ∀ k ≤ n, ∑ i, v i * z k i ≤ ∑ i, v i * C i := fun k hk =>
    sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hC k hk i) (hv i)
  exact whole_bound (fun k => ∑ i, v i * z k i) n grow top

/-- Theorem 12(c), the second claim. The least line never exceeds loads `s` with `A s + c ≤ s`. -/
theorem kinds_shelter {ι : Type*} [Fintype ι] (A : ι → ι → K) (c s : ι → K) (z : ℕ → ι → K)
    (hA : ∀ i j, 0 ≤ A i j) (h₀ : ∀ i, z 0 i ≤ s i)
    (step : ∀ k i, z (k + 1) i = (∑ j, A i j * z k j) + c i)
    (hs : ∀ i, (∑ j, A i j * s j) + c i ≤ s i) (k : ℕ) : ∀ i, z k i ≤ s i := by
  induction k with
  | zero => exact h₀
  | succ k ih =>
    intro i
    have h₁ : ∑ j, A i j * z k j ≤ ∑ j, A i j * s j :=
      sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (ih j) (hA i j)
    have h₂ := hs i
    rw [step]
    linarith

/-! ### Theorem 18. Intervals -/

/-- Theorem 18(a). Inside the certificate the next closing load stays below the least capacity. -/
theorem interval_endless {a c e aHigh cHigh CLow : K} (ha : 0 ≤ a) (ha' : a ≤ aHigh) (hc : c ≤ cHigh)
    (hC : 0 ≤ CLow) (h : cHigh ≤ (1 - aHigh) * CLow) (he : e ≤ CLow) : a * e + c ≤ CLow := by
  have h₁ := mul_le_mul_of_nonneg_left he ha
  have h₂ := mul_le_mul_of_nonneg_right ha' hC
  linarith

/-- Theorem 18(b). Outside the boundary every line ends, whatever values occur. -/
theorem interval_ends [Archimedean K] {aLow cLow CHigh : K} (haLow : aLow ≤ 1)
    (h : (1 - aLow) * CHigh < cLow) (a c e : ℕ → K) (ha : ∀ k, aLow ≤ a k) (hc : ∀ k, cLow ≤ c k)
    (he : ∀ k, 0 ≤ e k) (hC : ∀ k, e k ≤ CHigh) (step : ∀ k, a k * e k + c k ≤ e (k + 1)) : False := by
  have low : ∀ k, aLow * e k + cLow ≤ e (k + 1) := fun k => by
    have h₁ := mul_le_mul_of_nonneg_right (ha k) (he k)
    have h₂ := hc k
    have h₃ := step k
    linarith
  have hε : 0 < cLow - (1 - aLow) * CHigh := sub_pos.mpr h
  obtain ⟨n, hn⟩ := exists_nat_gt ((CHigh - e 0) / (cLow - (1 - aLow) * CHigh))
  have := share_bound haLow e n (fun k _ => low k) (fun k _ => hC k)
  rw [div_lt_iff₀ hε] at hn
  linarith

/-! ### Proposition 1(c). Disjoint continuations and closures -/

/-- A set that meets every one of `m` pairwise disjoint sets has at least `m` members. -/
theorem disjoint_le_closure {ι S : Type*} [Fintype ι] [DecidableEq S] (U : ι → Finset S)
    (hU : ∀ i j, i ≠ j → Disjoint (U i) (U j)) (X : Finset S) (hX : ∀ i, (U i ∩ X).Nonempty) :
    Fintype.card ι ≤ X.card := by
  classical
  choose f hf using hX
  have inj : Function.Injective f := by
    intro i j hij
    by_contra hne
    have h₁ := (mem_inter.mp (hf i)).1
    have h₂ := (mem_inter.mp (hf j)).1
    rw [← hij] at h₂
    exact (disjoint_left.mp (hU i j hne)) h₁ h₂
  calc Fintype.card ι = (univ.image f).card := (card_image_of_injective univ inj).symm
    _ ≤ X.card := card_le_card (by
      intro x hx
      obtain ⟨i, _, rfl⟩ := mem_image.mp hx
      exact (mem_inter.mp (hf i)).2)

/-- Theorem 3(a). Roads with bridges of their own need a loss for every road. -/
theorem roads_apart (q : ℕ) (X : Finset (Fin q × Bool))
    (hX : ∀ i : Fin q, (({(i, false), (i, true)} : Finset (Fin q × Bool)) ∩ X).Nonempty) : q ≤ X.card := by
  have := disjoint_le_closure (fun i : Fin q => ({(i, false), (i, true)} : Finset (Fin q × Bool)))
    (by
      intro i j hij
      rw [disjoint_left]
      intro x hx hy
      simp only [mem_insert, mem_singleton] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with h | h <;> simp_all) X hX
  simpa using this

/-! ### Theorem 5. Losses that come one after another, with unit holdings and finitely many next steps -/

section Losses

variable {H : Type*} [DecidableEq H] (next : H → Finset H)

open Classical in
/-- Definition 4 with unit holdings. -/
noncomputable def Sustains (q : ℕ) : ℕ → H → Prop
  | 0, _ => True
  | n + 1, h => q ≤ ((next h).filter (fun x => Sustains q n x)).card

/-- The walker can hold to the level when at most `r` open steps are removed before every step. -/
def Wins (r : ℕ) : ℕ → H → Prop
  | 0, _ => True
  | n + 1, h => ∀ X ⊆ next h, X.card ≤ r → ∃ x ∈ next h \ X, Wins r n x

/-- Theorem 5(a). -/
theorem wins_iff_sustains (r : ℕ) (n : ℕ) (h : H) : Wins next r n h ↔ Sustains next (r + 1) n h := by
  classical
  induction n generalizing h with
  | zero => simp [Wins, Sustains]
  | succ n ih =>
    simp only [Wins, Sustains]
    constructor
    · intro win
      by_contra few
      push Not at few
      obtain ⟨x, hx, good⟩ := win ((next h).filter (fun x => Sustains next (r + 1) n x))
        (filter_subset _ _) (Nat.lt_succ_iff.mp few)
      rw [mem_sdiff, mem_filter] at hx
      exact hx.2 ⟨hx.1, (ih x).mp good⟩
    · intro many X _ hX
      have : ((next h).filter (fun x => Sustains next (r + 1) n x) \ X).Nonempty := by
        rw [← card_pos]
        have := le_card_sdiff X ((next h).filter (fun x => Sustains next (r + 1) n x))
        omega
      obtain ⟨x, hx⟩ := this
      rw [mem_sdiff, mem_filter] at hx
      exact ⟨x, mem_sdiff.mpr ⟨hx.1.1, hx.2⟩, (ih x).mpr hx.1.2⟩

/-- Some continuation of `n` steps from `h` keeps away from the sites `X`. The step into `x` uses
the sites `sites x`. -/
def Avoids {S : Type*} (sites : H → Finset S) (X : Finset S) : ℕ → H → Prop
  | 0, _ => True
  | n + 1, h => ∃ x ∈ next h, Disjoint (sites x) X ∧ Avoids sites X n x

omit [DecidableEq H] in
/-- Theorem 5(b). Fewer than `q` lost sites leave a continuation when next steps have separate sites. -/
theorem sustains_avoids {S : Type*} [DecidableEq S] (sites : H → Finset S)
    (sep : ∀ h, ∀ x ∈ next h, ∀ y ∈ next h, x ≠ y → Disjoint (sites x) (sites y))
    {q : ℕ} (X : Finset S) (hX : X.card < q) (n : ℕ) (h : H)
    (sus : Sustains next q n h) : Avoids next sites X n h := by
  classical
  induction n generalizing h with
  | zero => simp [Avoids]
  | succ n ih =>
    simp only [Sustains] at sus
    simp only [Avoids]
    by_contra none
    push Not at none
    have meets : ∀ x : {x // x ∈ (next h).filter (fun x => Sustains next q n x)},
        ∃ s, s ∈ sites x.1 ∧ s ∈ X := by
      rintro ⟨x, hx⟩
      rw [mem_filter] at hx
      by_contra out
      push Not at out
      exact none x hx.1 (disjoint_left.mpr fun s hs => out s hs) (ih x hx.2)
    choose f hf using meets
    have injective : Function.Injective f := by
      rintro ⟨x, hx⟩ ⟨y, hy⟩ hxy
      by_contra hne
      have apart : x ≠ y := fun h => hne (Subtype.ext h)
      have h₁ := (hf ⟨x, hx⟩).1
      have h₂ := (hf ⟨y, hy⟩).1
      rw [← hxy] at h₂
      exact (disjoint_left.mp (sep h x (mem_filter.mp hx).1 y (mem_filter.mp hy).1 apart)) h₁ h₂
    have small : (univ.image f).card ≤ X.card := card_le_card (by
      intro s hs
      obtain ⟨x, _, rfl⟩ := mem_image.mp hs
      exact (hf x).2)
    rw [card_image_of_injective univ injective, card_univ, Fintype.card_coe] at small
    omega

omit [DecidableEq H] in
/-- Proposition 6(e), the sustained gate. After an admitted step into `x` the next mask has at least
`q` members while a step of the level is left. -/
theorem next_mask_is_wide {q n : ℕ} {x : H} (admitted : Sustains next q (n + 1) x) :
    ∃ mask ⊆ next x, q ≤ mask.card ∧ ∀ y ∈ mask, Sustains next q n y := by
  classical
  refine ⟨(next x).filter (fun y => Sustains next q n y), filter_subset _ _, ?_, fun y hy => (mem_filter.mp hy).2⟩
  simpa only [Sustains] using admitted

end Losses

/-! ### Theorem 15. König's lemma for a kin -/

section Kin

variable {H : Type*} (heir : H → H → Prop)

/-- `h` heads a line with `n` further handovers. -/
def Heads : ℕ → H → Prop
  | 0, _ => True
  | n + 1, h => ∃ x, heir h x ∧ Heads n x

theorem heads_mono {n : ℕ} : ∀ {h : H}, Heads heir (n + 1) h → Heads heir n h := by
  induction n with
  | zero => intro h _; trivial
  | succ n ih =>
    rintro h ⟨x, hx, hx'⟩
    exact ⟨x, hx, ih hx'⟩

theorem heads_le {m n : ℕ} (hmn : m ≤ n) {h : H} (hh : Heads heir n h) : Heads heir m h := by
  induction n, hmn using Nat.le_induction with
  | base => exact hh
  | succ n _ ih => exact ih (heads_mono heir hh)

theorem some_heir_heads_all (few : ∀ h, {x | heir h x}.Finite) {h : H} (hh : ∀ n, Heads heir n h) :
    ∃ x, heir h x ∧ ∀ n, Heads heir n x := by
  classical
  by_contra none
  push Not at none
  choose! f hf using none
  obtain ⟨x, hx, hx'⟩ := hh ((few h).toFinset.sup f + 1)
  exact hf x hx (heads_le heir (le_sup (f := f) ((few h).mem_toFinset.mpr hx)) hx')

/-- Theorem 15. With finitely many heirs for everybody, lines of every length give an endless line. -/
theorem endless_line_of_every_length (few : ∀ h, {x | heir h x}.Finite) {h : H}
    (hh : ∀ n, Heads heir n h) : ∃ line : ℕ → H, line 0 = h ∧ ∀ k, heir (line k) (line (k + 1)) := by
  classical
  let start : {x : H // ∀ n, Heads heir n x} := ⟨h, hh⟩
  let step : {x : H // ∀ n, Heads heir n x} → {x : H // ∀ n, Heads heir n x} := fun x =>
    ⟨(some_heir_heads_all heir few x.2).choose, (some_heir_heads_all heir few x.2).choose_spec.2⟩
  let line : ℕ → {x : H // ∀ n, Heads heir n x} := fun k => step^[k] start
  refine ⟨fun k => (line k).1, rfl, fun k => ?_⟩
  have : line (k + 1) = step (line k) := Function.iterate_succ_apply' step k start
  simp only [this]
  exact (some_heir_heads_all heir few (line k).2).choose_spec.1

/-- Proposition 6(e), the renewed level. A walk of `m` steps that still leaves `t` further steps is the
beginning of a continuation of `m + t` steps. If no continuation is longer than `M`, then `m + t ≤ M`. -/
theorem walk_extends {t : ℕ} (m : ℕ) (h : ℕ → H) (step : ∀ k < m, heir (h k) (h (k + 1)))
    (ahead : Heads heir t (h m)) : Heads heir (m + t) (h 0) := by
  induction m generalizing h with
  | zero => simpa using ahead
  | succ m ih =>
    have later := ih (fun k => h (k + 1)) (fun k hk => step (k + 1) (by omega)) ahead
    have count : m + 1 + t = m + t + 1 := by omega
    rw [count]
    exact ⟨h 1, step 0 (Nat.succ_pos m), later⟩

/-- The kin of the last sentence of Theorem 15. The founder is `none`, and heir `some i` heads a
line of exactly `i + 1` carriers. -/
def uneven : Option ℕ → Option ℕ → Prop
  | none, some _ => True
  | some (i + 1), some j => i = j
  | _, _ => False

theorem uneven_every_length : ∀ n, Heads uneven n none := by
  have down : ∀ n i, n ≤ i → Heads uneven n (some i) := by
    intro n
    induction n with
    | zero => intro i _; trivial
    | succ n ih =>
      intro i hi
      obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      exact ⟨some j, rfl, ih j (by omega)⟩
  intro n
  cases n with
  | zero => trivial
  | succ n => exact ⟨some n, trivial, down n n le_rfl⟩

/-- Theorem 15, the last sentence. Without finiteness every line can end while the kin has none last. -/
theorem uneven_no_endless : ¬ ∃ line : ℕ → Option ℕ, line 0 = none ∧ ∀ k, uneven (line k) (line (k + 1)) := by
  rintro ⟨line, h₀, step⟩
  have first : ∃ i, line 1 = some i := by
    have := step 0
    rw [h₀] at this
    cases h : line 1 with
    | none => simp [h, uneven] at this
    | some i => exact ⟨i, rfl⟩
  obtain ⟨i, hi⟩ := first
  have falls : ∀ k, ∃ j, line (k + 1) = some j ∧ j + k = i := by
    intro k
    induction k with
    | zero => exact ⟨i, hi, rfl⟩
    | succ k ih =>
      obtain ⟨j, hj, hjk⟩ := ih
      have := step (k + 1)
      rw [hj] at this
      cases h : line (k + 1 + 1) with
      | none => cases j <;> simp [h, uneven] at this
      | some m =>
        rw [h] at this
        cases j with
        | zero => simp [uneven] at this
        | succ j =>
          simp only [uneven] at this
          exact ⟨m, rfl, by omega⟩
  obtain ⟨j, _, hj⟩ := falls (i + 1)
  omega

end Kin

end AncestorKeeps

#print axioms AncestorKeeps.Line.working_eq_laid_sub_kept
#print axioms AncestorKeeps.Line.falls_iff
#print axioms AncestorKeeps.Line.same_bearer
#print axioms AncestorKeeps.Line.kept_ge_floor
#print axioms AncestorKeeps.Line.holding
#print axioms AncestorKeeps.Line.holding_rate
#print axioms AncestorKeeps.finite_stock_floor
#print axioms AncestorKeeps.finite_stock_attained
#print axioms AncestorKeeps.finite_stock
#print axioms AncestorKeeps.finite_stock_no_endless
#print axioms AncestorKeeps.least_line_least
#print axioms AncestorKeeps.shelter_suffices
#print axioms AncestorKeeps.shelter_exists_nat
#print axioms AncestorKeeps.shelter_exists_real
#print axioms AncestorKeeps.jump_endless
#print axioms AncestorKeeps.jump_no_shelter
#print axioms AncestorKeeps.le_underRoot
#print axioms AncestorKeeps.underRoot_monotone
#print axioms AncestorKeeps.underRoot_continuous
#print axioms AncestorKeeps.underRoot_endless
#print axioms AncestorKeeps.underRoot_no_shelter
#print axioms AncestorKeeps.no_dead_end_iff
#print axioms AncestorKeeps.never_stuck_iff
#print axioms AncestorKeeps.share_continues
#print axioms AncestorKeeps.share_bound
#print axioms AncestorKeeps.endless_iff
#print axioms AncestorKeeps.least_line_closed_form
#print axioms AncestorKeeps.least_line_whole
#print axioms AncestorKeeps.least_line_longest
#print axioms AncestorKeeps.division_threshold
#print axioms AncestorKeeps.division_threshold_attained
#print axioms AncestorKeeps.known_threshold
#print axioms AncestorKeeps.whole_bound
#print axioms AncestorKeeps.unit_burden_bound
#print axioms AncestorKeeps.weighted_bound
#print axioms AncestorKeeps.kinds_shelter
#print axioms AncestorKeeps.interval_endless
#print axioms AncestorKeeps.interval_ends
#print axioms AncestorKeeps.disjoint_le_closure
#print axioms AncestorKeeps.roads_apart
#print axioms AncestorKeeps.wins_iff_sustains
#print axioms AncestorKeeps.sustains_avoids
#print axioms AncestorKeeps.next_mask_is_wide
#print axioms AncestorKeeps.walk_extends
#print axioms AncestorKeeps.endless_line_of_every_length
#print axioms AncestorKeeps.uneven_every_length
#print axioms AncestorKeeps.uneven_no_endless
