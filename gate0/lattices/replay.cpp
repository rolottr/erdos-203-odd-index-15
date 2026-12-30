#include <bits/stdc++.h>
#include <gmpxx.h>
using namespace std;
using cpp_int = mpz_class;
using ll = long long;

ll modpow(ll a,ll n,int p){
    ll b=1;
    for(;n;n/=2,a=a*a%p) if(n%2) b=b*a%p;
    return b;
}

void need(bool test){
    if(!test) { cerr<<"VIOLATION: replay mismatch\n"; exit(10); }
}

void inventory(){
    set<int> seen;
    cpp_int a=1,b=1;
    for(int d=1;d<=5000;d++){
        a*=2; b*=3;
        cpp_int g=gcd(cpp_int(a-1),cpp_int(b-1));
        for(long p=2;g>1;p++){
            if(p*p>g) p=g.get_si();
            if(g%p!=0) continue;
            while(g%p==0) g/=p;
            if(!seen.insert(p).second) continue;
            int u=1;
            for(ll x=2;x!=1;x=2*x%p) u++;
            int w=d/u;
            need(d==u*w);
            ll z=modpow(3,w,p);
            int v=0;
            while(z!=1 && v<u) { z=z*2%p; ++v; }
            need(v<u);
            cout<<p<<" "<<d<<" "<<u<<" "<<v<<" "<<w<<"\n";
        }
    }
}

void replay(string line,bool plant){
    istringstream input(line);
    ll u,v,w,hits;
    cpp_int m;
    input>>u>>v>>w>>hits>>m;
    if(plant) ++hits;
    need(m%6==1);
    const int B=5040, N=B*B;
    map<int,vector<unsigned>> blocked;
    int factor=1;
    for(int q:{11,13,17,19,23}) if((u*w/N)%q==0){
        blocked[q].resize(N);
        factor*=q;
    }
    need(u*w==ll(factor)*N && u%B==0 && w%B==0 && v%B==0);
    vector<unsigned char> core(N),cross(N,255);
    int p,paired=0;
    set<int> primes;
    while(input>>p){
        need(p>=5 && p<m && primes.insert(p).second);
        for(int j=2;j*j<=p;j++) need(p%j!=0);
        need(modpow(2,u,p)==1 && modpow(2,v,p)*modpow(3,w,p)%p==1);
        ll rx=modpow(2,B,p),ry=modpow(3,B,p);
        need(rx==1 || ry==1 || w==B);
        ll step=rx==1?ry:rx;
        // For w=B only horizontal lifts occur. A rectangular case has at most one varying axis per row.
        vector<int> slot(p,-1);
        int r=0;
        ll z=p-1;
        do {
            slot[z]=r++;
            z=z*modpow(step,p-2,p)%p;
        } while(z!=p-1);
        need((rx==1?w:u)%(ll(B)*r)==0);
        if(r==221) need(++paired==1);
        else need(r==1 || blocked.count(r));
        int i=0;
        ll start=mpz_class(m%p).get_si();
        for(int y=0;y<B;y++,start=3*start%p){
            ll value=start;
            for(int x=0;x<B;x++,i++,value=2*value%p){
                int j=slot[value];
                if(j<0) continue;
                if(r==1) core[i]=1;
                else if(r==221) cross[i]=j;
                else blocked.at(r)[i]|=1u<<j;
            }
        }
    }
    ll miss=0;
    for(int i=0;i<N;i++) if(!core[i]){
        int ways=1,remove=cross[i]!=255;
        for(auto& [q,mask]:blocked){
            int n=q-__builtin_popcount(mask[i]);
            ways*=n;
            if(221%q) remove*=n;
            else if(mask[i]&(1u<<(cross[i]%q))) remove=0;
        }
        miss+=ways-remove;
    }
    need(u*w-miss==hits);
    cout<<line<<"\n";
}

int main(int argc,char** argv){
    string mode=argc>1?argv[1]:"";
    if(mode=="--inventory") inventory();
    else {
        ifstream file("witness.txt");
        string line;
        int n=0;
        while(getline(file,line)) { replay(line,mode=="--plant"); ++n; }
        need(n==4);
    }
}
