#include <bits/stdc++.h>
using namespace std;
using ll = long long;
constexpr int B = 5040;
const string M = "442309846495132437086437459092361272713231375021608599717068653579";
struct Prime { int p,d,a,b,c; };
vector<Prime> rows;

int power(ll x,int n,int p){
    ll y=1;
    while(n){
        if(n&1) y=y*x%p;
        x=x*x%p;
        n>>=1;
    }
    return y;
}

bool fits(int p,int u,int v,int w){
    return power(2,u,p)==1 && ll(power(2,v,p))*power(3,w,p)%p==1;
}

vector<int> values(int u,int w,int p,int e=1){
    vector<int> out;
    out.reserve(u*w);
    ll a=power(2,e,p), b=power(3,e,p), start=1;
    for(int y=0;y<w;y++,start=start*b%p){
        ll z=start;
        for(int x=0;x<u;x++,z=z*a%p) out.push_back(z);
    }
    return out;
}

using Mask = bitset<5000>;
int exact(const vector<int>& pool,int u,int w){
    int n=u*w, best=0;
    vector<vector<Mask>> choices;
    vector<int> suffix(pool.size()+1);
    Mask kernel;
    kernel.set();
    for(int p:pool){
        auto z=values(u,w,p);
        map<int,Mask> by;
        set<int> group;
        for(int i=0;i<n;++i){
            by[z[i]].set(i);
            if(kernel[i]) group.insert(z[i]);
        }
        kernel &= by.at(1);
        set<int> seen;
        choices.emplace_back();
        for(auto& [x,m]:by) if(!seen.count(x)){
            choices.back().push_back(m);
            for(int y:group) seen.insert(ll(x)*y%p);
        }
    }
    for(int i=int(pool.size())-1;i>=0;i--)
        suffix[i]=suffix[i+1]+choices[i][0].count();
    auto visit=[&](auto&& self,int i,const Mask& used)->void{
        int got=used.count();
        if(got+suffix[i]<=best) return;
        if(i==int(pool.size())) { best=got; return; }
        for(const auto& mask:choices[i]) self(self,i+1,used|mask);
    };
    visit(visit,0,Mask{});
    return best;
}

void small(int limit){
    vector<vector<Prime>> eligible(limit+1);
    for(auto r:rows) for(int n=r.d;n<=limit;n+=r.d) eligible[n].push_back(r);
    int top[]={0,0},den[]={1,1},num[]={0,0};
    map<vector<int>,pair<int,int>> memo;
    for(int n=1;n<=limit;n++) for(int u=1;u<=n;u++) if(n%u==0){
        int w=n/u;
        for(int v=0;v<u;v++){
            int side=(v!=0);
            num[side]++;
            int mass=0;
            vector<int> pool;
            for(auto r:eligible[n]) if(fits(r.p,u,v,w)){
                pool.push_back(r.p);
                mass+=n/r.d;
            }
            if(mass*den[side]<=top[side]*n) continue;
            if(!memo.count(pool)) memo[pool]={exact(pool,u,w),n};
            auto [h,k]=memo.at(pool);
            if(h*den[side]>top[side]*k) top[side]=h,den[side]=k;
        }
    }
    for(int i:{0,1}){
        int g=gcd(top[i],den[i]);
        cout<<limit<<" "<<i<<" "<<num[i]<<" "<<top[i]/g<<" "<<den[i]/g<<"\n";
    }
}

vector<unsigned char> holes(int u,int w,const string& m,const vector<int>& primes){
    vector<unsigned char> open(u*w,1);
    for(int p:primes){
        ll r=0;
        for(char ch:m) r=(10*r+ch-'0')%p;
        auto z=values(u,w,p);
        for(int i=0;i<u*w;i++) if((z[i]*r+1)%p==0) open[i]=0;
    }
    return open;
}

void check(const vector<unsigned char>& uncovered,int width){
    auto i=find(uncovered.begin(),uncovered.end(),1)-uncovered.begin();
    if(i<int(uncovered.size())){
        cerr<<"VIOLATION: uncovered ("<<i%width<<","<<i/width<<")\n";
        exit(10);
    }
}

void extensions(){
    vector<int> primes;
    for(auto r:rows) if(B%r.d==0) primes.push_back(r.p);
    auto open=holes(B,B,M,primes);
    int misses=count(open.begin(),open.end(),1);
    if(misses!=7184371) throw runtime_error("base mismatch");
    cout<<"base "<<primes.size()<<" "<<B*B-misses<<"\n";
    for(int q:{11,13,17,19,23}){
        for(int s=-1;s<q;s++){
            int u=s<0?B:B*q, v=s<0?0:B*s, w=s<0?B*q:B;
            ll hit=ll(q)*(B*B-misses);
            vector<array<int,3>> choices;
            for(auto r:rows) if(B%r.d && fits(r.p,u,v,w)){
                int p=r.p;
                if(r.d%q || B%(r.d/q)) throw runtime_error("projection");
                auto z=values(B,B,p,q);
                vector<int> hist(p);
                for(int i=0;i<B*B;i++) hist[z[i]]+=open[i];
                auto it=max_element(hist.begin(),hist.end());
                hit+=*it;
                choices.push_back({p,int(it-hist.begin()),*it});
            }
            if(choices.size()>size_t(q)) throw runtime_error("slot overflow");
            cout<<q<<" "<<s<<" "<<hit;
            for(auto [p,t,g]:choices) cout<<" "<<p<<" "<<t<<" "<<g;
            cout<<"\n";
        }
    }
}

int main(int argc,char** argv){
    ifstream in("census.txt");
    Prime r;
    while(in>>r.p>>r.d>>r.a>>r.b>>r.c) rows.push_back(r);
    if(rows.empty()) return 2;
    string mode=argc>1?argv[1]:"";
    if(mode=="--self-test" || mode=="--plant"){
        auto open=holes(36,1,"78557",{3,5,7,13,19,37,73});
        if(mode=="--plant") open[17]=1;
        check(open,36);
        cout<<"CONTROL_OK\n";
    } else if(mode=="--small") small(5000);
    else if(mode=="--extensions") extensions();
    else if(mode=="--calibrate"){
        for(int n:{4,24,97,137,360,721,1171}) small(n);
    } else return 2;
}
