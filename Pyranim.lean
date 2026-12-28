import Init

/-!
# Pyramid Nim on odd widths
The interval model follows OEIS A403522. See Paths for the graph formulation.
With n odd, keeping the bottom h rows gives Sprague-Grundy value h mod 2.
On a paired board without duplicate chips, Pairing.exact_value computes
the value from the parity of the number of maximal intervals of odd length.
The proof is self-contained and imports only Init.
Check with Lean 4.19.0 using lean -t0 -j1 Pyranim.lean
-/
namespace Pyramid

-- A chip is an interval [i,j] with 1 ≤ i ≤ j ≤ n. Singletons form the base.
abbrev Chip := Nat × Nat
abbrev Board := List Chip

def full (n : Nat) : Board :=
  (List.range n).flatMap fun i =>
    (List.range (n-i)).map fun d => (i+1, i+1+d)

-- A present chip is playable when at most one of its two parents is present.
def free (p : Board) (c : Chip) : Bool :=
  !(p.contains (c.1-1,c.2) && p.contains (c.1,c.2+1))

def remove (p : Board) (c : Chip) : Board :=
  p.filter fun x => !(decide (x.1 ≤ c.1 ∧ c.2 ≤ x.2))

-- Find the least excluded natural number. Every list of length k
-- omits at least one of the k+1 numbers from 0 through k.
def scan (xs : List Nat) (i : Nat) : Nat → Nat
  | 0 => i
  | t+1 => if i ∈ xs then scan xs (i+1) t else i
def mex (xs : List Nat) := scan xs 0 (xs.length+2)

-- Each move deletes at least the chosen chip. The initial board size
-- therefore bounds the length of every branch of the game tree.
def grundy : Nat → Board → Nat
  | 0, _ => 0
  | t+1, p => mex ((p.filter (free p)).map fun c => grundy t (remove p c))

def value (n : Nat) := grundy (full n).length (full n)
def oddQuestion : Prop := ∀ k : Nat, value (2*k+1) = 1

theorem lower (xs : List Nat) (t i : Nat) : i ≤ scan xs i t := by
  induction t generalizing i with
  | zero => exact Nat.le_refl _
  | succ t ih =>
    rw [scan]
    split
    · have := ih (i+1)
      omega
    · exact Nat.le_refl _

-- The value is 1 exactly when some option has value 0 and none has value 1.
theorem criterion (xs : List Nat) : mex xs = 1 ↔ 0 ∈ xs ∧ 1 ∉ xs := by
  unfold mex
  by_cases a : 0 ∈ xs
  · by_cases b : 1 ∈ xs
    · have h := lower xs xs.length 2
      have h₂ : scan xs 2 xs.length ≠ 1 := by omega
      rw [scan, if_pos a, scan, if_pos b]
      simp [h₂, b]
    · simp [scan, a, b]
  · simp [scan, a]

example : value 1 = 1 := by decide
example : value 2 = 2 := by decide
example : value 3 = 1 := by decide
end Pyramid

namespace C1
open Pyramid

theorem mem_full {n i j : Nat} :
    (i,j) ∈ full n ↔ 1 ≤ i ∧ i ≤ j ∧ j ≤ n := by
  simp only [full, List.mem_flatMap, List.mem_range, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨a, ha, b, hb, hi, hj⟩
    omega
  · rintro ⟨hi, hij, hj⟩
    exact ⟨i-1, by omega, j-i, by omega, by omega, by omega⟩

theorem shorter {p : Board} {c : Chip} (hc : c ∈ p) :
    (remove p c).length < p.length := by
  induction p with
  | nil => simp at hc
  | cons x xs ih =>
    simp only [List.mem_cons] at hc
    unfold remove
    rw [List.filter_cons]
    split
    · have hne : c ≠ x := by
        intro he
        subst x
        simp_all
      exact Nat.succ_lt_succ (ih (hc.resolve_left hne))
    · exact Nat.lt_succ_of_le (List.length_filter_le _ _)

theorem stable (t : Nat) (p : Board) (ht : p.length ≤ t) :
    grundy (t+1) p = grundy t p := by
  induction t generalizing p with
  | zero =>
    have : p = [] := List.length_eq_zero_iff.mp (by omega)
    subst p
    rfl
  | succ t ih =>
    rw [grundy]
    conv => rhs; rw [grundy]
    congr 1
    apply List.map_congr_left
    intro c hc
    have h := shorter (List.mem_filter.mp hc).1
    exact ih _ (by omega)

def G (p : Board) := grundy p.length p

theorem stableG (p : Board) (t : Nat) (h : p.length ≤ t) : grundy t p = G p := by
  induction t with
  | zero =>
    have he : p.length = 0 := by omega
    unfold G
    rw [he]
  | succ t ih =>
    by_cases h' : p.length ≤ t
    · rw [stable t p h', ih h']
    · unfold G
      rw [show p.length = t + 1 by omega]

def options (p : Board) :=
  (p.filter (free p)).map fun c => G (remove p c)

theorem equation (p : Board) : G p = mex (options p) := by
  unfold G
  rw [← stable p.length p (by omega), grundy]
  unfold options
  congr 1
  apply List.map_congr_left
  intro c hc
  exact stableG _ _ (Nat.le_of_lt (shorter (List.mem_filter.mp hc).1))

theorem mem_options {p : Board} {v : Nat} :
    v ∈ options p ↔ ∃ c ∈ p, free p c = true ∧ G (remove p c) = v := by
  simp [options, and_assoc]

theorem mex_zero (l : List Nat) : mex l = 0 ↔ 0 ∉ l := by
  unfold mex
  by_cases h : 0 ∈ l
  · have hl := lower l (l.length+1) 1
    have hn : scan l 1 (l.length+1) ≠ 0 := by omega
    rw [scan, if_pos h]
    simp [hn, h]
  · simp [scan, h]

def cut (n : Nat) := remove (full n) (1,n)

theorem mem_cut {n i j : Nat} :
    (i,j) ∈ cut n ↔ 1 ≤ i ∧ i ≤ j ∧ j ≤ n ∧ (i,j) ≠ (1,n) := by
  simp [cut, remove, mem_full]
  omega

theorem edge_full {n i j : Nat} (hc : (i,j) ∈ full n) :
    free (full n) (i,j) = true ↔ i = 1 ∨ j = n := by
  have h := mem_full.mp hc
  simp [free, List.contains_iff_mem, mem_full]
  omega

theorem edge_cut {n i j : Nat} (hc : (i,j) ∈ cut n) :
    free (cut n) (i,j) = true ↔ i = 1 ∨ j = n := by
  have h := mem_cut.mp hc
  simp [free, List.contains_iff_mem, mem_cut]
  omega

theorem remove_cut {n i j : Nat} (hc : (i,j) ∈ full n) :
    remove (cut n) (i,j) = remove (full n) (i,j) := by
  have h := mem_full.mp hc
  unfold cut remove
  rw [List.filter_filter]
  congr 1
  funext x
  apply Bool.eq_iff_iff.mpr
  simp
  omega

theorem top_options {n : Nat} (hn : 1 ≤ n) (v : Nat) :
    v ∈ options (full n) ↔ v = G (cut n) ∨ v ∈ options (cut n) := by
  rw [mem_options, mem_options]
  constructor
  · rintro ⟨⟨i,j⟩, hc, hf, hg⟩
    by_cases h : (i,j) = (1,n)
    · left
      rw [h] at hg
      exact hg.symm
    · right
      have hm := mem_full.mp hc
      have hc' : (i,j) ∈ cut n := mem_cut.mpr ⟨hm.1, hm.2.1, hm.2.2, h⟩
      exact ⟨(i,j), hc', (edge_cut hc').mpr ((edge_full hc).mp hf),
        by rw [remove_cut hc, hg]⟩
  · rintro (rfl | ⟨⟨i,j⟩, hc, hf, hg⟩)
    · have hm : (1,n) ∈ full n := mem_full.mpr ⟨by omega, hn, by omega⟩
      exact ⟨(1,n), hm, (edge_full hm).mpr (.inl rfl), rfl⟩
    · have hm := mem_cut.mp hc
      have hc' : (i,j) ∈ full n := mem_full.mpr ⟨hm.1, hm.2.1, hm.2.2.1⟩
      rw [remove_cut hc'] at hg
      exact ⟨(i,j), hc', (edge_full hc').mpr ((edge_cut hc).mp hf), hg⟩

theorem full_iff {n : Nat} (hn : 1 ≤ n) :
    value n = 1 ↔ 0 ∉ options (cut n) ∧ 1 ∉ options (cut n) := by
  change G (full n) = 1 ↔ _
  rw [equation, criterion, top_options hn, top_options hn]
  constructor
  · rintro ⟨_, hx⟩
    have hu : 1 ∉ options (cut n) := fun h => hx (.inr h)
    refine ⟨?_, hu⟩
    intro hz
    have hg : G (cut n) = 1 := (equation _).trans ((criterion _).mpr ⟨hz, hu⟩)
    exact hx (.inl hg.symm)
  · rintro ⟨hz, hu⟩
    have hg : G (cut n) = 0 := (equation _).trans ((mex_zero _).mpr hz)
    exact ⟨.inl hg.symm, by simp [hg, hu]⟩

theorem boundary_iff {n : Nat} (hn : 1 ≤ n) :
    value n = 1 ↔
      ∀ i j, 1 ≤ i → i ≤ j → j ≤ n → (i = 1 ∨ j = n) →
        (i,j) ≠ (1,n) → 2 ≤ G (remove (full n) (i,j)) := by
  rw [full_iff hn]
  constructor
  · rintro ⟨h0,h1⟩ i j hi hij hj he hd
    have hc : (i,j) ∈ cut n := mem_cut.mpr ⟨hi,hij,hj,hd⟩
    have hm : G (remove (full n) (i,j)) ∈ options (cut n) := by
      exact mem_options.mpr ⟨(i,j), hc, (edge_cut hc).mpr he,
        by rw [remove_cut (mem_full.mpr ⟨hi,hij,hj⟩)]⟩
    have hne0 : G (remove (full n) (i,j)) ≠ 0 := fun h => h0 (h ▸ hm)
    have hne1 : G (remove (full n) (i,j)) ≠ 1 := fun h => h1 (h ▸ hm)
    omega
  · intro h
    have aux (v : Nat) (hv : v ∈ options (cut n)) : 2 ≤ v := by
      obtain ⟨⟨i,j⟩, hc, hf, hg⟩ := mem_options.mp hv
      obtain ⟨hi, hij, hj, hd⟩ := mem_cut.mp hc
      rw [remove_cut (mem_full.mpr ⟨hi,hij,hj⟩)] at hg
      rw [← hg]
      exact h i j hi hij hj ((edge_cut hc).mp hf) hd
    exact ⟨fun h0 => by have := aux 0 h0; omega, fun h1 => by have := aux 1 h1; omega⟩

theorem shortenNat {l : List Nat} {i : Nat} (hi : i ∈ l) :
    (l.filter (· != i)).length < l.length := by
  induction l with
  | nil => simp at hi
  | cons x xs ih =>
    simp only [List.mem_cons] at hi
    rw [List.filter_cons]
    split
    · have hne : i ≠ x := by
        intro he
        subst x
        simp_all
      exact Nat.succ_lt_succ (ih (hi.resolve_left hne))
    · exact Nat.lt_succ_of_le (List.length_filter_le _ _)

theorem scan_out (xs : List Nat) (t i : Nat) (ys : List Nat)
    (hy : ys.length < t) (hs : ∀ k, i ≤ k → k ∈ xs → k ∈ ys) :
    scan xs i t ∉ xs := by
  induction t generalizing i ys with
  | zero => omega
  | succ t ih =>
    rw [scan]
    split
    next hi =>
      have hl := shortenNat (hs i (Nat.le_refl _) hi)
      apply ih (i+1) (ys.filter (· != i)) (by omega)
      intro k hk hm
      exact List.mem_filter.mpr ⟨hs k (by omega) hm, by simp; omega⟩
    next hi => exact hi

theorem mex_out (xs : List Nat) : mex xs ∉ xs :=
  scan_out _ _ _ xs (by omega) (fun _ _ h => h)

theorem scan_in (xs : List Nat) (t i k : Nat) (hi : i ≤ k)
    (hk : k < scan xs i t) : k ∈ xs := by
  induction t generalizing i with
  | zero => rw [scan] at hk; omega
  | succ t ih =>
    rw [scan] at hk
    split at hk
    next hm =>
      by_cases he : k = i
      · exact he.symm ▸ hm
      · exact ih _ (by omega) hk
    next => omega

theorem option_ne {p : Board} {v : Nat} (h : v ∈ options p) : G p ≠ v := by
  rw [equation]
  exact fun he => mex_out _ (he.symm ▸ h)

end C1


namespace C2
open Pyramid

def Good (p : Board) : Prop :=
  (∀ i j, (i,j) ∈ p → 1 ≤ i ∧ i ≤ j) ∧
  (∀ a b i j, (a,b) ∈ p → a ≤ i → i ≤ j → j ≤ b → (i,j) ∈ p) ∧
  (∀ i j, (2*i+1, 2*j) ∈ p ↔ (2*i+2, 2*j+1) ∈ p)

def Single (p : Board) (c : Chip) : Prop :=
  c.1 % 2 = c.2 % 2 ∧ (c.1-1,c.2) ∉ p ∧ (c.1,c.2+1) ∉ p

def Fork (q : Board) : Prop :=
  ∃ d e : Chip, d ∈ q ∧ free q d = true ∧ e ∈ q ∧ free q e = true ∧
    Good (remove q d) ∧ Good (remove q e) ∧
    e ∈ remove q d ∧ free (remove q d) e = true ∧ remove (remove q d) e = remove q e

theorem pair_at {p : Board} (hp : Good p) {a b : Nat}
    (ha : a % 2 = 1) (hb : b % 2 = 0) :
    (a,b) ∈ p ↔ (a+1,b+1) ∈ p := by
  have h := hp.2.2 (a/2) (b/2)
  rw [show 2*(a/2)+1 = a by omega, show 2*(b/2)=b by omega,
      show 2*(a/2)+2 = a+1 by omega] at h
  exact h

theorem mem_removed {p : Board} {i j x y : Nat} :
    (i,j) ∈ remove p (x,y) ↔ (i,j) ∈ p ∧ ¬(i ≤ x ∧ y ≤ j) := by
  simp only [remove, List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not]

theorem good_double {p : Board} (hp : Good p) {x y u v : Nat}
    (hmask : ∀ i j : Nat, (2*i+1,2*j) ∈ p → (
      (¬(2*i+1 ≤ x ∧ y ≤ 2*j) ∧ ¬(2*i+1 ≤ u ∧ v ≤ 2*j)) ↔
      (¬(2*i+2 ≤ x ∧ y ≤ 2*j+1) ∧ ¬(2*i+2 ≤ u ∧ v ≤ 2*j+1)))) :
    Good (remove (remove p (x,y)) (u,v)) := by
  refine ⟨?_,?_,?_⟩
  · intro i j h
    exact hp.1 _ _ (mem_removed.mp (mem_removed.mp h).1).1
  · intro a b i j h hai hij hjb
    rw [mem_removed, mem_removed] at h ⊢
    exact ⟨⟨hp.2.1 _ _ _ _ h.1.1 hai hij hjb,by omega⟩,by omega⟩
  · intro i j
    simp only [mem_removed, and_assoc]
    by_cases h : (2*i+1,2*j) ∈ p
    · rw [hp.2.2 i j, hmask i j h]
    · rw [← hp.2.2 i j]
      simp [h]

theorem free_after {p : Board} {x y u v : Nat}
    (h : (u-1 ≤ x ∧ y ≤ v) ∨ (u ≤ x ∧ y ≤ v+1)) :
    free (remove p (x,y)) (u,v) = true := by
  simp [free, List.contains_iff_mem]
  rcases h with h | h
  · exact .inl (fun hm => (mem_removed.mp hm).2 h)
  · exact .inr (fun hm => (mem_removed.mp hm).2 h)

theorem free_mono {p q : Board} (hs : q ⊆ p) (c : Chip)
    (hf : free p c = true) : free q c = true := by
  simp [free, List.contains_iff_mem] at hf ⊢
  exact hf.elim (fun h => .inl (fun hq => h (hs hq))) (fun h => .inr (fun hq => h (hs hq)))

theorem absorb {p : Board} {u v s t : Nat} (hus : u ≤ s) (htv : t ≤ v) :
    remove (remove p (u,v)) (s,t) = remove p (s,t) := by
  unfold remove
  rw [List.filter_filter]
  congr 1
  funext z
  apply Bool.eq_iff_iff.mpr
  simp
  omega

theorem boundary {p : Board} {x y : Nat} (hp : Good p) (hc : (x,y) ∈ p)
    (hf : free p (x,y) = true) :
    (∀ i j, (i,j) ∈ p → ¬(i < x ∧ y ≤ j)) ∨
    (∀ i j, (i,j) ∈ p → ¬(i ≤ x ∧ y < j)) := by
  have hw := hp.1 _ _ hc
  simp [free, List.contains_iff_mem] at hf
  rcases hf with hl|hr
  · left
    intro i j h h'
    exact hl (hp.2.1 _ _ _ _ h (by omega) (by omega) (by omega))
  · right
    intro i j h h'
    exact hr (hp.2.1 _ _ _ _ h (by omega) (by omega) (by omega))

theorem fork_pair {p : Board} {a b x y u v : Nat} (hp : Good p)
    (ha : a % 2 = 1) (hb : b % 2 = 0) (hm : (a,b) ∈ p)
    (hit : (x,y) ∈ p) (legal : free p (x,y) = true)
    (hd : (x = a ∧ y ≤ b ∧ b ≤ y+1 ∧ u = a+1 ∧ v = b+1) ∨
          (y = b+1 ∧ a+1 ≤ x ∧ x ≤ a+2 ∧ u = a ∧ v = b)) :
    Fork (remove p (x,y)) := by
  have hw := hp.1 _ _ hm
  have hdirection := boundary hp hit legal
  have hi := (pair_at hp ha hb).mp hm
  have hdm : (u,v) ∈ p := by
    rcases hd with ⟨_,_,_,rfl,rfl⟩ | ⟨_,_,_,rfl,rfl⟩
    · exact hi
    · exact hm
  have hem : (a+1,b) ∈ p := hp.2.1 _ _ _ _ hm (by omega) (by omega) (by omega)
  have hc : (u,v) ∈ remove p (x,y) := mem_removed.mpr ⟨hdm,by omega⟩
  have he : (a+1,b) ∈ remove p (x,y) := mem_removed.mpr ⟨hem,by omega⟩
  have hf : free (remove p (x,y)) (a+1,b) = true := free_after (by omega)
  refine ⟨(u,v),(a+1,b),hc,free_after (by omega),he,hf,?_,?_,
    mem_removed.mpr ⟨he,by omega⟩,free_mono (fun _ h => (List.mem_filter.mp h).1) _ hf,
    absorb (by omega) (by omega)⟩
  · apply good_double hp
    intro i j ha'
    have hb' := (hp.2.2 i j).mp ha'
    rcases hdirection with hl|hr
    · have h1 := hl _ _ hm
      have h2 := hl _ _ hb'
      have h3 := hl _ _ hi
      have h4 := hl _ _ ha'
      omega
    · have h1 := hr _ _ hi
      have h2 := hr _ _ ha'
      have h3 := hr _ _ hm
      have h4 := hr _ _ hb'
      omega
  · apply good_double hp
    intro i j ha'
    have hb' := (hp.2.2 i j).mp ha'
    rcases hdirection with hl|hr
    · have h1 := hl _ _ hm
      have h2 := hl _ _ hb'
      have h3 := hl _ _ hi
      have h4 := hl _ _ ha'
      omega
    · have h1 := hr _ _ hi
      have h2 := hr _ _ ha'
      have h3 := hr _ _ hm
      have h4 := hr _ _ hb'
      omega

theorem fork {p : Board} {c : Chip} (hp : Good p) (hc : c ∈ p)
    (hf : free p c = true) (hn : ¬ Single p c) : Fork (remove p c) := by
  obtain ⟨x,y⟩ := c
  have hw := hp.1 _ _ hc
  simp only [Single] at hn
  by_cases hx : x % 2 = 1
  · by_cases hy : y % 2 = 0
    · exact fork_pair (u:=x+1) (v:=y+1) hp hx hy hc hc hf (.inl ⟨rfl,by omega,by omega,rfl,rfl⟩)
    · by_cases hr : (x,y+1) ∈ p
      · exact fork_pair (u:=x+1) (v:=y+2) hp hx (by omega) hr hc hf
          (.inl ⟨rfl,by omega,by omega,rfl,rfl⟩)
      · have hl : (x-1,y) ∈ p := by
          apply Classical.byContradiction
          exact fun h => hn ⟨by omega,h,hr⟩
        have := hp.1 _ _ hl
        have h : (x-2,y-1) ∈ p := by
          apply (pair_at hp (by omega) (by omega)).mpr
          rw [show x-2+1=x-1 by omega, show y-1+1=y by omega]
          exact hl
        exact fork_pair (u:=x-2) (v:=y-1) hp (by omega) (by omega) h hc hf
          (.inr ⟨by omega,by omega,by omega,rfl,rfl⟩)
  · by_cases hy : y % 2 = 0
    · have hp' := pair_at (a:=x-1) hp (by omega) hy
      rw [show x-1+1=x by omega] at hp'
      simp [free, List.contains_iff_mem] at hf
      have hl : (x-1,y) ∉ p := hf.elim id (fun h hm => h (hp'.mp hm))
      exact False.elim (hn ⟨by omega,hl,fun hm => hl (hp'.mpr hm)⟩)
    · have h : (x-1,y-1) ∈ p := by
        apply (pair_at hp (by omega) (by omega)).mpr
        rw [show x-1+1=x by omega, show y-1+1=y by omega]
        exact hc
      exact fork_pair (u:=x-1) (v:=y-1) hp (by omega) (by omega) h hc hf
        (.inr ⟨by omega,by omega,by omega,rfl,rfl⟩)

#print axioms fork
end C2




/-!
# Grundy values of paired positions
Deleting a maximal interval of odd length preserves pairing. Every other
legal move admits two replies that restore pairing. Induction on the number
of chips first gives the bound G ≤ 1 and then the exact parity formula.
-/
namespace Pairing
open Pyramid
open C1 (G options equation mex_zero mem_options shorter option_ne mem_full boundary_iff)
open C2 (Good Single Fork)

def ForkLaw : Prop := ∀ {p : Board} {c : Chip}, Good p → c ∈ p →
    free p c = true → ¬ Single p c → Fork (remove p c)

theorem keep {p : Board} {c d : Chip} :
    d ∈ remove p c ↔ d ∈ p ∧ ¬ (d.1 ≤ c.1 ∧ c.2 ≤ d.2) := by
  simp [remove]
  omega

theorem exactly_one {p : Board} {c d : Chip} (hp : Good p) (hc : c ∈ p)
    (hs : Single p c) : d ∈ remove p c ↔ d ∈ p ∧ d ≠ c := by
  rcases c with ⟨i,j⟩
  rcases d with ⟨a,b⟩
  obtain ⟨_,hl,hr⟩ := hs
  have hv := hp.1 _ _ hc
  rw [keep]
  simp only [ne_eq, Prod.mk.injEq] at *
  constructor
  · intro h
    exact ⟨h.1,by omega⟩
  · rintro ⟨hm,ne⟩
    refine ⟨hm, ?_⟩
    rintro ⟨h1,h2⟩
    by_cases h : a < i
    · exact hl (hp.2.1 a b (i-1) j hm (by omega) (by omega) h2)
    · exact hr (hp.2.1 a b i (j+1) hm h1 (by omega) (by omega))

theorem single_good {p : Board} {c : Chip} (hp : Good p) (hc : c ∈ p)
    (hs : Single p c) : Good (remove p c) := by
  refine ⟨fun i j h => hp.1 i j (keep.mp h).1, ?_, ?_⟩
  · intro a b i j h ha hi hj
    rw [keep] at h ⊢
    exact ⟨hp.2.1 a b i j h.1 ha hi hj, fun hx =>
      h.2 ⟨Nat.le_trans ha hx.1,Nat.le_trans hx.2 hj⟩⟩
  · intro i j
    rw [exactly_one hp hc hs, exactly_one hp hc hs]
    have h₁ : (2*i+1, 2*j) ≠ c := by
      intro he
      have h := hs.1
      rw [← he] at h
      dsimp at h
      omega
    have h₂ : (2*i+2, 2*j+1) ≠ c := by
      intro he
      have h := hs.1
      rw [← he] at h
      dsimp at h
      omega
    exact (and_iff_left h₁).trans ((hp.2.2 i j).trans (and_iff_left h₂).symm)

theorem single_free {p : Board} {c : Chip} (hs : Single p c) :
    free p c = true := by
  simp [free, List.contains_iff_mem, hs.2.1]

theorem still_single {p : Board} {c d : Chip} (h : Single p d) :
    Single (remove p c) d :=
  ⟨h.1, fun hx => h.2.1 (keep.mp hx).1, fun hx => h.2.2 (keep.mp hx).1⟩

theorem commute (p : Board) (c d : Chip) :
    remove (remove p c) d = remove (remove p d) c := by
  unfold remove
  rw [List.filter_filter, List.filter_filter]
  congr 1
  funext x
  exact Bool.and_comm _ _

theorem move_ne {p : Board} {c : Chip} (hc : c ∈ p) (hf : free p c = true) :
    G p ≠ G (remove p c) :=
  option_ne (mem_options.mpr ⟨c,hc,hf,rfl⟩)

theorem fork_large {q : Board} (hf : Fork q)
    (ih : ∀ b : Board, b.length < q.length → Good b → G b ≤ 1) :
    2 ≤ G q := by
  obtain ⟨d,e,hd,hfd,he,hfe,gd,ge,hed,hfed,eq⟩ := hf
  have ld := ih _ (shorter hd) gd
  have le := ih _ (shorter he) ge
  have hd' := move_ne hd hfd
  have he' := move_ne he hfe
  have gap := move_ne hed hfed
  rw [eq] at gap
  omega

theorem low_of_incompatible {p : Board}
    (h : 0 ∈ options p → 1 ∈ options p → False) : G p ≤ 1 := by
  rw [equation]
  by_cases hz : 0 ∈ options p
  · rw [(criterion _).mpr ⟨hz,h hz⟩]
    exact Nat.le_refl _
  · rw [(mex_zero _).mpr hz]
    exact Nat.zero_le _

theorem low (law : ForkLaw) (p : Board) (hp : Good p) : G p ≤ 1 := by
  suffices all : ∀ n : Nat, ∀ b : Board, b.length = n → Good b → G b ≤ 1 from
    all p.length p rfl hp
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro b hb gb
    have small (q : Board) (hlen : q.length < b.length) (gq : Good q) : G q ≤ 1 :=
      ih q.length (by omega) q rfl gq
    have unique (c : Chip) (hc : c ∈ b) (hf : free b c = true)
        (hu : G (remove b c) ≤ 1) : Single b c := by
      apply Classical.byContradiction
      intro hn
      have high := fork_large (law gb hc hf hn) (fun u hu' gu =>
        small u (Nat.lt_trans hu' (shorter hc)) gu)
      omega
    apply low_of_incompatible
    intro zero one
    obtain ⟨c,hc,fc,zc⟩ := mem_options.mp zero
    obtain ⟨d,hd,fd,od⟩ := mem_options.mp one
    have neq : c ≠ d := by
      intro he
      rw [he] at zc
      omega
    have sc := unique c hc fc (by omega)
    have sd := unique d hd fd (by omega)
    have cd : d ∈ remove b c := (exactly_one gb hc sc).mpr ⟨hd,Ne.symm neq⟩
    have dc : c ∈ remove b d := (exactly_one gb hd sd).mpr ⟨hc,neq⟩
    have g := single_good (single_good gb hc sc) cd (still_single sd)
    have bound := small _ (Nat.lt_trans (shorter cd) (shorter hc)) g
    have v₀ := move_ne cd (single_free (still_single sd))
    have v₁ := move_ne dc (single_free (still_single sc))
    rw [commute b d c] at v₁
    omega

theorem good_full (k : Nat) : Good (full (2*k+1)) := by
  constructor
  · intro i j h
    have := mem_full.mp h
    omega
  constructor
  · intro a b i j h ha hi hj
    have := mem_full.mp h
    exact mem_full.mpr ⟨by omega,hi,by omega⟩
  · intro i j
    rw [mem_full, mem_full]
    omega

theorem odd_of_fork (law : ForkLaw) : Pyramid.oddQuestion := by
  intro k
  apply (boundary_iff (by omega : 1 ≤ 2*k+1)).mpr
  intro i j hi hij hj edge other
  have hm : (i,j) ∈ full (2*k+1) := mem_full.mpr ⟨hi,hij,hj⟩
  have hf := (C1.edge_full hm).mpr edge
  have hn : ¬ Single (full (2*k+1)) (i,j) := by
    rintro ⟨_,hl,hr⟩
    apply other
    simp only [mem_full] at hl hr
    simp only [Prod.mk.injEq]
    omega
  have fork := law (good_full k) hm hf hn
  exact fork_large fork (fun b _ hb => low law b hb)

theorem paired_value (p : Board) (hp : Good p) : G p ≤ 1 :=
  low C2.fork p hp

theorem solved : Pyramid.oddQuestion := odd_of_fork C2.fork

-- Compute the exact value without traversing the game tree.
def marked (p : Board) (c : Chip) : Bool :=
  (c.1 % 2 == c.2 % 2) && !p.contains (c.1-1,c.2) && !p.contains (c.1,c.2+1)

theorem marked_iff (p : Board) (c : Chip) : marked p c = true ↔ Single p c := by
  simp [marked, Single, List.contains_iff_mem, and_assoc]

def marks (p : Board) : Nat := (p.filter (marked p)).length

theorem markers_remain {p : Board} {c d : Chip} (hp : Good p) (hc : c ∈ p)
    (hs : Single p c) (hd : d ∈ remove p c) :
    Single (remove p c) d ↔ Single p d := by
  refine ⟨?_,fun h => still_single h⟩
  intro h
  obtain ⟨i,j⟩ := d
  have hv := hp.1 _ _ (keep.mp hd).1
  have pd : i%2 = j%2 := h.1
  refine ⟨pd,?_,?_⟩
  · intro hm
    apply h.2.1
    apply (exactly_one hp hc hs).mpr
    refine ⟨hm, ?_⟩
    intro he
    have eq := hs.1
    rw [← he] at eq
    dsimp at eq
    omega
  · intro hm
    apply h.2.2
    apply (exactly_one hp hc hs).mpr
    refine ⟨hm, ?_⟩
    intro he
    have eq := hs.1
    rw [← he] at eq
    dsimp at eq
    omega

theorem marks_step {p : Board} {c : Chip} (hp : Good p) (nd : p.Nodup)
    (hc : c ∈ p) (hs : Single p c) : marks p = marks (remove p c) + 1 := by
  have rem : remove p c = p.erase c := by
    rw [nd.erase_eq_filter]
    unfold remove
    apply List.filter_congr
    intro d hd
    apply Bool.eq_iff_iff.mpr
    have he := exactly_one (d:=d) hp hc hs
    simpa only [remove, List.mem_filter, hd, true_and, bne_iff_ne] using he
  have eq : (remove p c).filter (marked (remove p c)) =
      (remove p c).filter (marked p) := by
    apply List.filter_congr
    intro d hd
    apply Bool.eq_iff_iff.mpr
    rw [marked_iff, marked_iff]
    exact markers_remain hp hc hs hd
  have mem : c ∈ p.filter (marked p) :=
    List.mem_filter.mpr ⟨hc,(marked_iff _ _).mpr hs⟩
  unfold marks
  rw [eq,rem,← List.erase_filter,List.length_erase_of_mem mem]
  have := List.length_pos_of_mem mem
  omega

theorem exact_value (p : Board) (hp : Good p) (nd : p.Nodup) :
    G p = marks p % 2 := by
  suffices all : ∀ n : Nat, ∀ b : Board, b.length = n → Good b → b.Nodup →
      G b = marks b % 2 from all _ p rfl hp nd
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro b hb gb nodup
    by_cases h : ∃ c ∈ b, Single b c
    · obtain ⟨c,hc,hs⟩ := h
      have hs' := single_good gb hc hs
      have l := shorter hc
      have sub : (remove b c).Nodup := List.filter_sublist.nodup nodup
      have r := ih _ (by rw [← hb]; exact l) _ rfl hs' sub
      have h₀ := paired_value b gb
      have he := move_ne hc (single_free hs)
      rw [marks_step gb nodup hc hs]
      omega
    · have nil : b.filter (marked b) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro c hc hm
        exact h ⟨c,hc,(marked_iff b c).mp hm⟩
      have absent : 0 ∉ options b := by
        intro hm
        obtain ⟨c,hc,hf,hz⟩ := mem_options.mp hm
        have hf' := C2.fork gb hc hf (fun hs => h ⟨c,hc,hs⟩)
        have := fork_large hf' (fun u _ hu => paired_value u hu)
        omega
      rw [equation,(mex_zero _).mpr absent,marks,nil]
      rfl

#print axioms paired_value
#print axioms exact_value
#print axioms solved
end Pairing



/-!
Keep the bottom h rows of a pyramid of odd width n. The resulting
position has Grundy value h mod 2. This is the odd-width part of
Conjecture 1 in Curran, Gray, Locke and Low, Pyramid Nim (2022).
-/
namespace Truncated
open Pyramid
open C1 (G mem_full)
open C2 (Good Single)
open Pairing (marks marked marked_iff exact_value)

def bottom (n h : Nat) : Board :=
  (full n).filter fun c => decide (c.2+1 ≤ c.1+h)

theorem mem {i j n h : Nat} :
    (i,j) ∈ bottom n h ↔ 1 ≤ i ∧ i ≤ j ∧ j ≤ n ∧ j+1 ≤ i+h := by
  simp [bottom,mem_full,and_assoc]

theorem good (k h : Nat) : Good (bottom (2*k+1) h) := by
  refine ⟨?_,?_,?_⟩
  · intro i j hij
    exact ⟨(mem.mp hij).1, (mem.mp hij).2.1⟩
  · intro a b i j hab hai hij hjb
    rw [mem] at hab ⊢
    omega
  · intro i j
    rw [mem,mem]
    omega

theorem full_nodup (n : Nat) : (full n).Nodup := by
  unfold full List.Nodup
  rw [List.pairwise_flatMap]
  constructor
  · intro a _
    rw [List.pairwise_map]
    apply List.Pairwise.imp _ List.nodup_range
    intro x y ne eq
    simp only [Prod.mk.injEq] at eq
    omega
  · apply List.Pairwise.imp _ List.nodup_range
    intro i j ne x hx y hy eq
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp hy
    simp only [Prod.mk.injEq] at eq
    omega

theorem size {p q : Board} (np : p.Nodup) (nq : q.Nodup)
    (same : ∀ c, c ∈ p ↔ c ∈ q) : p.length = q.length := by
  induction p generalizing q with
  | nil =>
    cases q with
    | nil => rfl
    | cons c q => exact False.elim (List.not_mem_nil ((same c).mpr (by simp)))
  | cons c p ih =>
    obtain ⟨absent, np'⟩ := List.nodup_cons.mp np
    have hc := (same c).mp (by simp)
    have h : p.length = (q.erase c).length := by
      apply ih np' (nq.erase c)
      intro d
      rw [nq.mem_erase_iff, ←same, List.mem_cons]
      by_cases eq : d = c
      · subst d
        simp [absent]
      · simp [eq]
    rw [List.length_erase_of_mem hc] at h
    have := List.length_pos_of_mem hc
    rw [List.length_cons]
    omega

theorem top_iff {n h i j : Nat} (le : h ≤ n) :
    (i,j) ∈ (bottom n h).filter (marked (bottom n h)) ↔
      h % 2 = 1 ∧ 1 ≤ i ∧ j ≤ n ∧ j+1 = i+h := by
  rw [List.mem_filter,marked_iff]
  simp only [Single,mem]
  omega

theorem odd_marks {n h : Nat} (le : h ≤ n) (odd : h % 2 = 1) :
    marks (bottom n h) = n+1-h := by
  let row : Board := (List.range (n+1-h)).map (fun i => (i+1,i+h))
  have rn : row.Nodup := by
    unfold row List.Nodup
    rw [List.pairwise_map]
    apply List.Pairwise.imp _ List.nodup_range
    intro i j ne eq
    simp only [Prod.mk.injEq] at eq
    omega
  have bn : (bottom n h).Nodup := List.filter_sublist.nodup (full_nodup n)
  have length : row.length = n+1-h := by simp [row]
  unfold marks
  refine Eq.trans (size (List.filter_sublist.nodup bn) rn ?_) length
  rintro ⟨i,j⟩
  rw [top_iff le]
  change _ ↔ (i,j) ∈ (List.range (n+1-h)).map (fun i => (i+1,i+h))
  rw [List.mem_map]
  constructor
  · intro h'
    refine ⟨i-1,List.mem_range.mpr (by omega),?_⟩
    simp only [Prod.mk.injEq]
    omega
  · rintro ⟨t,ht,eq⟩
    have := List.mem_range.mp ht
    simp only [Prod.mk.injEq] at eq
    omega

theorem even_marks {n h : Nat} (le : h ≤ n) (even : h % 2 = 0) :
    marks (bottom n h) = 0 := by
  unfold marks
  have nil : (bottom n h).filter (marked (bottom n h)) = [] := by
    apply List.filter_eq_nil_iff.mpr
    rintro ⟨i,j⟩ hm ht
    have := ((top_iff le).mp (List.mem_filter.mpr ⟨hm,ht⟩)).1
    omega
  rw [nil]
  rfl

theorem odd_width (k h : Nat) (le : h ≤ 2*k+1) :
    G (bottom (2*k+1) h) = h % 2 := by
  rw [exact_value _ (good k h) (List.filter_sublist.nodup (full_nodup _))]
  by_cases odd : h%2 = 1
  · rw [odd_marks le odd]
    omega
  · rw [even_marks le (by omega)]
    omega

theorem remove_rows (k j : Nat) (le : j ≤ 2*k+1) :
    G (bottom (2*k+1) (2*k+1-j)) = (2*k+1-j) % 2 :=
  odd_width k _ (by omega)

#print axioms odd_width
end Truncated




/-!
Comparison with the graph formulation in Pyramid Nim (Curran et al.).
A path is recorded backwards, starting at its lowest vertex. This convention
lets the first element coincide with the chip chosen in the interval game.
-/
namespace Paths
open Pyramid
open C1 (G options mem_options)
open Pairing (keep)

def Ideal (n : Nat) (p : Board) : Prop :=
  (∀ c ∈ p, 1 ≤ c.1 ∧ c.1 ≤ c.2 ∧ c.2 ≤ n) ∧
  ∀ c ∈ p, ∀ d : Chip, c.1 ≤ d.1 → d.1 ≤ d.2 → d.2 ≤ c.2 → d ∈ p

def above (x z : Chip) := z.1 ≤ x.1 ∧ x.2 ≤ z.2
def parent (x z : Chip) := z = (x.1-1,x.2) ∨ z = (x.1,x.2+1)

inductive Walk : Chip → Board → Prop
  | stop (x : Chip) : Walk x []
  | next {x y : Chip} {s : Board} : parent x y → Walk y s → Walk x (y::s)

def Closed (p s : Board) := ∀ x ∈ s, ∀ y ∈ p, parent x y → y ∈ s

def GraphMove (p q : Board) := ∃ x s, Walk x s ∧ (x::s) ⊆ p ∧ (x::s).Nodup ∧
  Closed p (x::s) ∧ q = p.filter fun z => !(x::s).contains z

def ChipMove (p q : Board) := ∃ x ∈ p, free p x = true ∧ q = remove p x

theorem starting (n : Nat) : Ideal n (full n) := by
  constructor
  · rintro ⟨i,j⟩ h
    exact C1.mem_full.mp h
  · rintro ⟨a,b⟩ h ⟨i,j⟩ hi hij hj
    have := C1.mem_full.mp h
    simp only at hi hij hj
    exact C1.mem_full.mpr (by omega)

theorem truncated (n h : Nat) : Ideal n (Truncated.bottom n h) := by
  constructor
  · rintro ⟨i,j⟩ hm
    have := Truncated.mem.mp hm
    exact ⟨this.1,this.2.1,this.2.2.1⟩
  · rintro ⟨a,b⟩ ha ⟨i,j⟩ hi hij hj
    have := Truncated.mem.mp ha
    simp only at hi hij hj
    exact Truncated.mem.mpr (by omega)

theorem stable {n : Nat} {p : Board} (hp : Ideal n p) (x : Chip) : Ideal n (remove p x) := by
  refine ⟨fun c h => hp.1 _ (keep.mp h).1, ?_⟩
  intro c hc d hcd hdd hdc
  rw [keep] at hc ⊢
  exact ⟨hp.2 c hc.1 d hcd hdd hdc,fun h => hc.2 ⟨Nat.le_trans hcd h.1,Nat.le_trans h.2 hdc⟩⟩

theorem ancestor {x z : Chip} {s : Board} (w : Walk x s) (h : z ∈ x::s) : above x z := by
  induction w with
  | stop x =>
    simp only [List.mem_singleton] at h
    subst z
    exact ⟨Nat.le_refl _,Nat.le_refl _⟩
  | @next x y u e _ ih =>
    rcases List.mem_cons.mp h with eq|hz
    · subst z
      exact ⟨Nat.le_refl _,Nat.le_refl _⟩
    · have h' := ih hz
      unfold above at h' ⊢
      rcases e with rfl|rfl <;> simp only at h' <;> omega

theorem free_bottom {p : Board} {x : Chip} {s : Board} (w : Walk x s)
    (hx : 1 ≤ x.1) (cl : Closed p (x::s)) : free p x = true := by
  simp [free,List.contains_iff_mem]
  by_cases a : (x.1-1,x.2) ∈ p
  · right
    intro b
    have l := cl x (by simp) _ a (.inl rfl)
    have r := cl x (by simp) _ b (.inr rfl)
    have la : (x.1-1,x.2) ∈ s := (List.mem_cons.mp l).resolve_left (by
      intro he; have := congrArg Prod.fst he; simp only at this; omega)
    have ra : (x.1,x.2+1) ∈ s := (List.mem_cons.mp r).resolve_left (by
      intro he; have := congrArg Prod.snd he; simp only at this; omega)
    cases w with
    | stop => simp at la
    | next e v =>
      have h := ancestor v la
      have g := ancestor v ra
      unfold above at *
      rcases e with rfl|rfl <;> simp only at h g <;> omega
  · exact .inl a

theorem step_up {n : Nat} {p : Board} (hp : Ideal n p)
    {x z : Chip} (hx : x ∈ p) (hz : z ∈ p) (h : above x z) (ne : z ≠ x) :
    ∃ y ∈ p, parent x y ∧ above y z ∧ y.1 + x.2 < x.1 + y.2 := by
  have v := hp.1 x hx
  unfold above at h
  by_cases lt : z.1 < x.1
  · refine ⟨(x.1-1,x.2),hp.2 z hz _ ?_ ?_ ?_,.inl rfl,?_,?_⟩ <;> simp only [above] <;> omega
  · have eq : z.1 = x.1 := by omega
    have lt' : x.2 < z.2 := Nat.lt_of_le_of_ne h.2 (fun r => ne (Prod.ext eq r.symm))
    refine ⟨(x.1,x.2+1),hp.2 z hz _ ?_ ?_ ?_,.inr rfl,?_,?_⟩ <;> simp only [above] <;> omega

theorem closed_above {n : Nat} {p s : Board} (hp : Ideal n p)
    (cl : Closed p s) {x z : Chip} (hx : x ∈ p) (hs : x ∈ s) (hz : z ∈ p)
    (h : above x z) : z ∈ s := by
  suffices all : ∀ t : Nat, ∀ u ∈ p, u ∈ s → above u z → n + u.1 ≤ u.2 + t → z ∈ s from
    all (n+x.1) x hx hs h (by omega)
  intro t
  induction t using Nat.strongRecOn with
  | ind t ih =>
    intro u hu us he ht
    by_cases eq : z = u
    · exact eq.symm ▸ us
    obtain ⟨y,hy,ey,ye,less⟩ := step_up hp hu hz he eq
    have := hp.1 y hy
    exact ih (t-1) (by omega) y hy (cl u us y hy ey) ye (by omega)

theorem unique_parent {p : Board} {x y z : Chip} (hf : free p x = true)
    (hy : y ∈ p) (hz : z ∈ p) (yl : parent x y) (zl : parent x z) : y = z := by
  simp [free,List.contains_iff_mem] at hf
  rcases yl with rfl|rfl <;> rcases zl with rfl|rfl <;> simp_all

theorem parent_free {n : Nat} {p : Board} (hp : Ideal n p)
    {x y : Chip} (hx : x ∈ p) (hy : y ∈ p) (hf : free p x = true)
    (e : parent x y) : free p y = true := by
  have v := hp.1 x hx
  have g : (x.1-1,x.2+1) ∉ p := by
    intro h
    have l : (x.1-1,x.2) ∈ p := by
      apply hp.2 _ h <;> simp only <;> omega
    have r : (x.1,x.2+1) ∈ p := by
      apply hp.2 _ h <;> simp only <;> omega
    simp [free,List.contains_iff_mem,l,r] at hf
  rcases e with rfl|rfl <;> simp [free,List.contains_iff_mem,g]

theorem find_walk {n : Nat} {p : Board} (hp : Ideal n p)
    {x : Chip} (hx : x ∈ p) (hf : free p x = true) :
    ∃ s, Walk x s ∧ (x::s).Nodup ∧ ∀ z, z ∈ x::s ↔ z ∈ p ∧ above x z := by
  suffices all : ∀ t : Nat, ∀ u ∈ p, free p u = true → n + u.1 ≤ u.2 + t →
      ∃ s, Walk u s ∧ (u::s).Nodup ∧ ∀ z, z ∈ u::s ↔ z ∈ p ∧ above u z from
    all (n+x.1) x hx hf (by omega)
  intro t
  induction t using Nat.strongRecOn with
  | ind t ih =>
    intro u hu fu ht
    by_cases up : ∃ z ∈ p, above u z ∧ z ≠ u
    · obtain ⟨z,hz,h,ne⟩ := up
      obtain ⟨y,hy,e,_,less⟩ := step_up hp hu hz h ne
      have := hp.1 y hy
      obtain ⟨s,w,nd,mem⟩ := ih (t-1) (by omega) y hy (parent_free hp hu hy fu e) (by omega)
      have uw : Walk u (y::s) := .next e w
      refine ⟨y::s,uw,List.nodup_cons.mpr ⟨?_,nd⟩,?_⟩
      · intro hm
        have hg := ancestor w hm
        unfold above at hg
        omega
      · intro d
        constructor
        · intro hd
          refine ⟨?_,ancestor uw hd⟩
          rcases List.mem_cons.mp hd with rfl|h'
          · assumption
          · exact ((mem d).mp h').1
        · rintro ⟨hd,hg⟩
          rw [List.mem_cons]
          by_cases eq : d = u
          · exact .inl eq
          obtain ⟨r,hr,er,rg,_⟩ := step_up hp hu hd hg eq
          have eq' := unique_parent fu hy hr e er
          subst r
          exact .inr ((mem d).mpr ⟨hd,rg⟩)
    · refine ⟨[],.stop _,by simp,?_⟩
      intro z
      rw [List.mem_singleton]
      constructor
      · rintro rfl
        exact ⟨hu,Nat.le_refl _,Nat.le_refl _⟩
      · rintro ⟨hz,hg⟩
        exact Classical.byContradiction (fun h => up ⟨z,hz,hg,h⟩)

theorem delete_eq {p s : Board} {x : Chip}
    (mem : ∀ z, z ∈ s ↔ z ∈ p ∧ above x z) :
    p.filter (fun z => !s.contains z) = remove p x := by
  unfold remove
  apply List.filter_congr
  intro z hz
  apply Bool.eq_iff_iff.mpr
  simp [List.contains_iff_mem,mem,hz,above]

theorem move_iff {n : Nat} {p q : Board} (hp : Ideal n p) :
    GraphMove p q ↔ ChipMove p q := by
  constructor
  · rintro ⟨x,s,w,sub,_,cl,rfl⟩
    have hx : x ∈ p := sub (by simp)
    refine ⟨x,hx,free_bottom w (hp.1 _ hx).1 cl,delete_eq ?_⟩
    intro z
    exact ⟨fun hm => ⟨sub hm,ancestor w hm⟩,fun h =>
      closed_above hp cl hx (by simp) h.1 h.2⟩
  · rintro ⟨x,hx,hf,rfl⟩
    obtain ⟨s,w,nd,mem⟩ := find_walk hp hx hf
    refine ⟨x,s,w,fun {z} hz => ((mem z).mp hz).1,nd,?_,(delete_eq mem).symm⟩
    intro z hz y hy e
    have ag := ((mem z).mp hz).2
    apply (mem y).mpr
    refine ⟨hy,?_⟩
    unfold above at *
    rcases e with rfl|rfl <;> simp only <;> omega

theorem graph_options {n v : Nat} {p : Board} (hp : Ideal n p) :
    v ∈ options p ↔ ∃ q, GraphMove p q ∧ G q = v := by
  rw [mem_options]
  constructor
  · rintro ⟨c,hc,hf,he⟩
    exact ⟨_,(move_iff hp).mpr ⟨c,hc,hf,rfl⟩,he⟩
  · rintro ⟨q,hq,he⟩
    obtain ⟨c,hc,hf,rfl⟩ := (move_iff hp).mp hq
    exact ⟨c,hc,hf,he⟩

-- Characterize the Grundy function using path moves alone, independently
-- of any recursion bound or choice of vertex enumeration.
def GraphGrundy (n : Nat) (f : Board → Nat) : Prop :=
  ∀ p : Board, Ideal n p →
    (∀ q, GraphMove p q → f p ≠ f q) ∧
    ∀ v, v < f p → ∃ q, GraphMove p q ∧ f q = v

theorem graph_grundy (n : Nat) : GraphGrundy n G := by
  intro p hp
  constructor
  · intro q hq
    exact C1.option_ne ((graph_options hp).mpr ⟨q,hq,rfl⟩)
  · intro v hv
    rw [C1.equation] at hv
    exact (graph_options hp).mp (C1.scan_in (options p) _ 0 v (Nat.zero_le _) hv)

theorem unique {n : Nat} {f : Board → Nat} (hf : GraphGrundy n f)
    {p : Board} (hp : Ideal n p) : f p = G p := by
  induction ht : p.length using Nat.strongRecOn generalizing p with
  | ind t ih =>
    have same (q : Board) (hq : GraphMove p q) : f q = G q := by
      obtain ⟨x,hx,_,rfl⟩ := (move_iff hp).mp hq
      exact ih _ (by rw [←ht]; exact C1.shorter hx) (stable hp x) rfl
    have gg := graph_grundy n p hp
    have ff := hf p hp
    apply Nat.le_antisymm
    · apply Nat.le_of_not_gt
      intro he
      obtain ⟨q,hq,hv⟩ := ff.2 (G p) he
      exact gg.1 q hq (hv.symm.trans (same q hq))
    · apply Nat.le_of_not_gt
      intro he
      obtain ⟨q,hq,hv⟩ := gg.2 (f p) he
      exact ff.1 q hq (hv.symm.trans (same q hq).symm)

def HasValue (n : Nat) (p : Board) (v : Nat) : Prop :=
  (∃ f, GraphGrundy n f) ∧ ∀ f, GraphGrundy n f → f p = v

theorem full_odd (k : Nat) : HasValue (2*k+1) (full (2*k+1)) 1 :=
  ⟨⟨G,graph_grundy _⟩,fun _ hf => (unique hf (starting _)).trans (Pairing.solved k)⟩

theorem truncated_odd (k h : Nat) (le : h ≤ 2*k+1) :
    HasValue (2*k+1) (Truncated.bottom (2*k+1) h) (h%2) :=
  ⟨⟨G,graph_grundy _⟩,fun _ hf =>
    (unique hf (truncated _ _)).trans (Truncated.odd_width k h le)⟩

#print axioms move_iff
#print axioms graph_options
#print axioms full_odd
#print axioms truncated_odd
end Paths


theorem oddPyranim (k : Nat) : Pyramid.value (2*k+1) = 1 := Pairing.solved k
#print axioms oddPyranim


/-!
# Winning moves and partial top rows
These corollaries use the same game and add no assumptions about its values.
A marked chip is an inclusion-maximal interval of odd length.
-/

namespace Review
open Pyramid
open C1 (G mem_full)
open C2 (Good Single)
open Pairing (marks marked marked_iff paired_value exact_value)

theorem winning_iff {p : Board} {c : Chip} (hp : Good p) (hc : c ∈ p)
    (play : free p c = true) :
    G (remove p c) = 0 ↔ G p = 1 ∧ Single p c := by
  have low := paired_value p hp
  have diff := Pairing.move_ne hc play
  constructor
  · intro win
    refine ⟨by omega,?_⟩
    apply Classical.byContradiction
    intro ns
    have := Pairing.fork_large (C2.fork hp hc play ns) (fun b _ gb => paired_value b gb)
    omega
  · rintro ⟨val,hs⟩
    have := paired_value _ (Pairing.single_good hp hc hs)
    omega

theorem unique_opening (k : Nat) (c : Chip) (hc : c ∈ full (2*k+1))
    (play : free (full (2*k+1)) c = true) :
    G (remove (full (2*k+1)) c) = 0 ↔ c = (1,2*k+1) := by
  have val : G (full (2*k+1)) = 1 := Pairing.solved k
  rw [winning_iff (Pairing.good_full k) hc play, val, and_iff_right rfl]
  obtain ⟨i,j⟩ := c
  rw [mem_full] at hc
  simp only [Single,mem_full,Prod.mk.injEq]
  omega

theorem graph_opening (k : Nat) {q : Board} (hm : Paths.GraphMove (full (2*k+1)) q) :
    Paths.HasValue (2*k+1) q 0 ↔ q = remove (full (2*k+1)) (1,2*k+1) := by
  obtain ⟨c,hc,play,rfl⟩ := (Paths.move_iff (Paths.starting _)).mp hm
  constructor
  · intro zero
    have eq := (unique_opening k c hc play).mp (zero.2 G (Paths.graph_grundy _))
    rw [eq]
  · intro eq
    rw [eq]
    have apex : (1,2*k+1) ∈ full (2*k+1) := mem_full.mpr (by omega)
    have freeA := (C1.edge_full apex).mpr (Or.inl rfl)
    exact ⟨⟨G,Paths.graph_grundy _⟩,fun f hf =>
      (Paths.unique hf (Paths.stable (Paths.starting _) _)).trans
        ((unique_opening k _ apex freeA).mpr rfl)⟩

/-- 2r complete bottom rows and an arbitrary subset of the next row.
    The Boolean function chooses chips by their left endpoint. -/
def shelf (n r : Nat) (pick : Nat → Bool) : Board :=
  (full n).filter fun c => decide (c.2 < c.1+2*r ∨ (c.2 = c.1+2*r ∧ pick c.1 = true))

def countTop (n r : Nat) (pick : Nat → Bool) : Nat :=
  ((shelf n r pick).filter fun c => decide (c.2=c.1+2*r)).length

theorem mem {n r i j : Nat} {pick : Nat → Bool} :
    (i,j) ∈ shelf n r pick ↔ 1 ≤ i ∧ i ≤ j ∧ j ≤ n ∧
      (j < i+2*r ∨ (j=i+2*r ∧ pick i = true)) := by
  simp [shelf,mem_full,and_assoc]

theorem ideal (n r : Nat) (pick : Nat → Bool) : Paths.Ideal n (shelf n r pick) := by
  constructor
  · rintro ⟨i,j⟩ h
    have := mem.mp h
    exact ⟨this.1,this.2.1,this.2.2.1⟩
  · rintro ⟨a,b⟩ h ⟨i,j⟩ h1 h2 h3
    simp only at h1 h2 h3
    rw [mem] at h ⊢
    rcases h with ⟨ha,hab,hb,old⟩
    refine ⟨by omega,h2,by omega,?_⟩
    by_cases shorter : j < i+2*r
    · exact Or.inl shorter
    · right
      rcases old with early|⟨he,hp⟩
      · omega
      · exact ⟨by omega,by rw [show i=a by omega];exact hp⟩

theorem paired (k r : Nat) (pick : Nat → Bool) : Good (shelf (2*k+1) r pick) := by
  have h := ideal (2*k+1) r pick
  refine ⟨fun i j m => ⟨(h.1 _ m).1,(h.1 _ m).2.1⟩,
    fun a b i j m => h.2 _ m (i,j),?_⟩
  intro i j
  rw [mem,mem]
  omega

theorem marked_top {k r i j : Nat} {pick : Nat → Bool}
    (hr : r ≤ k) (hc : (i,j) ∈ shelf (2*k+1) r pick) :
    Single (shelf (2*k+1) r pick) (i,j) ↔ j=i+2*r := by
  rw [mem] at hc
  simp only [Single,mem]
  omega

theorem count (k r : Nat) (pick : Nat → Bool) (hr : r ≤ k) :
    marks (shelf (2*k+1) r pick) = countTop (2*k+1) r pick := by
  unfold marks countTop
  congr 1
  apply List.filter_congr
  rintro ⟨i,j⟩ hc
  apply Bool.eq_iff_iff.mpr
  rw [marked_iff,marked_top hr hc]
  simp

theorem arbitrary_top (k r : Nat) (pick : Nat → Bool) (hr : r ≤ k) :
    Paths.HasValue (2*k+1) (shelf (2*k+1) r pick) (countTop (2*k+1) r pick % 2) := by
  have nd : (shelf (2*k+1) r pick).Nodup :=
    List.filter_sublist.nodup (Truncated.full_nodup _)
  refine ⟨⟨G,Paths.graph_grundy _⟩,fun f hf => ?_⟩
  rw [Paths.unique hf (ideal _ _ _),exact_value _ (paired k r pick) nd,count _ _ _ hr]

theorem top_wins (k r : Nat) (pick : Nat → Bool) (hr : r ≤ k) (i j : Nat)
    (hc : (i,j) ∈ shelf (2*k+1) r pick)
    (play : free (shelf (2*k+1) r pick) (i,j) = true) :
    G (remove (shelf (2*k+1) r pick) (i,j)) = 0 ↔
      countTop (2*k+1) r pick % 2 = 1 ∧ j=i+2*r := by
  rw [winning_iff (paired k r pick) hc play,
      (arbitrary_top k r pick hr).2 G (Paths.graph_grundy _),marked_top hr hc]

/-- A strategy invariant. Whenever the opponent has just moved from a
    paired position with an even number of marks, there is a legal reply
    restoring the same invariant. It needs no game-tree search. -/
def Safe (p : Board) := Good p ∧ p.Nodup ∧ marks p % 2 = 0

theorem same {p : Board} (hp : Good p) (nd : p.Nodup) :
    Safe p ↔ G p = 0 := by
  rw [exact_value p hp nd]
  exact ⟨fun h => h.2.2,fun h => ⟨hp,nd,h⟩⟩

theorem begin_game (k : Nat) :
    (1,2*k+1) ∈ full (2*k+1) ∧ free (full (2*k+1)) (1,2*k+1) = true ∧
      Safe (remove (full (2*k+1)) (1,2*k+1)) := by
  have hc : (1,2*k+1) ∈ full (2*k+1) := mem_full.mpr (by omega)
  have hf := (C1.edge_full hc).mpr (Or.inl rfl)
  have win := (unique_opening k _ hc hf).mpr rfl
  have hs := ((winning_iff (Pairing.good_full k) hc hf).mp win).2
  have gd := Pairing.single_good (Pairing.good_full k) hc hs
  exact ⟨hc,hf,(same gd (List.filter_sublist.nodup (Truncated.full_nodup _))).mpr win⟩

theorem restore {p : Board} (safe : Safe p) {c : Chip} (hc : c ∈ p)
    (play : free p c = true) :
    ∃ d ∈ remove p c, free (remove p c) d = true ∧ Safe (remove (remove p c) d) := by
  have hp := safe.1
  have nd := safe.2.1
  have nd' : (remove p c).Nodup := List.filter_sublist.nodup nd
  have zero := (same hp nd).mp safe
  by_cases hs : Single p c
  · have g := Pairing.single_good hp hc hs
    have diff := Pairing.move_ne hc play
    have val := paired_value _ g
    have one : G (remove p c) = 1 := by omega
    have pos : 0 < ((remove p c).filter (marked (remove p c))).length := by
      rw [exact_value _ g nd'] at one
      unfold marks at one
      omega
    obtain ⟨d,hd⟩ := List.length_pos_iff_exists_mem.mp pos
    obtain ⟨hd,hsd⟩ := List.mem_filter.mp hd
    have ms := (marked_iff _ _).mp hsd
    have fd := Pairing.single_free ms
    have final := Pairing.single_good g hd ms
    exact ⟨d,hd,fd,(same final (List.filter_sublist.nodup nd')).mpr
      ((winning_iff g hd fd).mpr ⟨one,ms⟩)⟩
  · obtain ⟨d,e,hd,fd,he,fe,gd,ge,hed,fed,eq⟩ := C2.fork hp hc play hs
    have gap := Pairing.move_ne hed fed
    rw [eq] at gap
    by_cases win : G (remove (remove p c) d) = 0
    · exact ⟨d,hd,fd,(same gd (List.filter_sublist.nodup nd')).mpr win⟩
    · have vd := paired_value _ gd
      have ve := paired_value _ ge
      exact ⟨e,he,fe,(same ge (List.filter_sublist.nodup nd')).mpr (by omega)⟩

#print axioms winning_iff
#print axioms unique_opening
#print axioms graph_opening
#print axioms arbitrary_top
#print axioms top_wins
#print axioms begin_game
#print axioms restore
end Review
